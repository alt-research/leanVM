#!/usr/bin/env python3
"""Check the hosted program IV request, padding and five-word header."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from verify import unique, verify

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BRIDGE = REPO / "formal/Bridge"
VM = BRIDGE / "rustc_vm/vm"
RATTLE = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
WORD_COMMIT = "f6cefef5b47a5d45096b09cc3ec0fa208ef08fef"
WORD_FILES = {
    "IvWord.lean": "285bd63e3ecc254edfbf03ceecc5d0fe4728de4c52238963a923810099b991a0",
    "specs/Lib.antt": "ae38a20d255566348f15ff4c7cb1f75496e0d7a67939b79c2e95c1285771a685",
    "proofs/Lib.antt": "8a4555bdf370dcf6811c60c1a1e94f3216e7e346c8887e1e77aa635050296060",
}


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review the change to {path.name} before updating the pin.")
    return data.decode()


def word_files(tmp):
    # Check the same specifications and word proof even before the prerequisite PR lands.
    for name, digest in WORD_FILES.items():
        src = REPO / "scripts/rattle" / name
        local = tmp / name
        local.parent.mkdir(parents=True, exist_ok=True)
        if src.is_file():
            shutil.copyfile(src, local)
        else:
            obj = f"{WORD_COMMIT}:scripts/rattle/{name}"
            result = subprocess.run(["git", "cat-file", "blob", obj], cwd=REPO, capture_output=True)
            if result.returncode:
                raise SystemExit(f"Missing {obj}. Fetch the prerequisite commit in README.md.")
            local.write_bytes(result.stdout)
        pinned(local, digest)


def check_lean(tmp):
    lean = os.environ.get("LEAN_BIN", "lean")
    version = (BRIDGE / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {version}," not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit(f"Expected Lean {version}")
    env = dict(os.environ, LEAN_PATH=str(tmp))
    for root, module in [(REPO / "formal", "Spec/Keccak"), (BRIDGE, "NativeVm/Model/Program/Prepare"),
                         (tmp, "IvWord"), (HERE, "Bytes"), (HERE, "Padding"), (HERE, "Header")]:
        output = tmp / f"{module}.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-DwarningAsError=true", "-R", root, "-o", output, root / f"{module}.lean"],
                       check=True, env=env)
    print("Lean checked the callback bytes, rate blocks, word interface and prepared header.")


def trace_sources(src, program, keccak):
    # The unmodified caller runs through native_vm. This second copy records every state
    # passed to keccak_f and supplies an identifiable reply in place of the permutation.
    start = unique(program, "/// The first eight bytes of")
    end = program.index("\n}", unique(program, "fn iv_word(")) + 2
    body = program[unique(program, "pub fn prepare("):]
    header = body[unique(body, "    let n = bytecode.len();"):unique(body, "\n    for block in ")]
    (src / "request.rs").write_text(program[start:end] +
        "\nfn traced_header(bytecode: &[u64]) -> Vec<u64> {\n" + header + "\n    out\n}\n")
    types = keccak[unique(keccak, "pub type State ="):keccak.index("\n", unique(keccak, "pub type Digest ="))]
    absorb = keccak[unique(keccak, "const RATE:"):keccak.index("\n}", unique(keccak, "pub fn keccak256_words(")) + 2]
    (src / "framing.rs").write_text(types + "\n" + absorb + "\n")


def check_host(tmp, program, keccak):
    host = tmp / "host"
    src = host / "src"
    src.mkdir(parents=True)
    shutil.copyfile(HERE / "cases.rs", src / "lib.rs")
    shutil.copyfile(HERE / "keccak.rs", src / "keccak.rs")
    trace_sources(src, program, keccak)
    (host / "Cargo.toml").write_text(f"""[package]
name = "header-test"
version = "0.0.0"
edition = "2024"

[dependencies]
sha3 = "=0.11.0"
native_vm = {{ package = "leanvm-native-vm", path = {json.dumps(str(VM))} }}
""")
    # Keep the workspace's registry versions while resolving the temporary crate.
    lock = host / "Cargo.lock"
    shutil.copyfile(REPO / "Cargo.lock", lock)
    packages = tomllib.loads(lock.read_text())["package"]
    env = dict(os.environ, CARGO_TARGET_DIR=str(host / "target"), RUSTFLAGS="-Dwarnings")
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=host, env=env,
                   stdout=subprocess.DEVNULL, check=True)
    for p in tomllib.loads(lock.read_text())["package"]:
        if "source" in p and not any(p["checksum"] == q.get("checksum") for q in packages):
            raise SystemExit(f"Unpinned dependency {p['name']} {p['version']}")
    subprocess.run(["cargo", "test", "--offline", "--locked", "--release", "--lib"], cwd=host, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rattle", type=Path, required=True, help="Rattle checkout root")
    parser.add_argument("--cache", type=Path, help="trusted Bazel output with bazel/ and library/")
    args = parser.parse_args()
    root = args.rattle.resolve() / "rattle"
    cache = (args.cache or root / "bazel-bin").resolve()
    if subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip() != RATTLE:
        raise SystemExit(f"Expected Rattle {RATTLE}")
    subprocess.run(["cmp", cache / "rattle", root / "build/rattle"], check=True)
    program = pinned(VM / "src/program.rs", "ed250ffcaa8d43d9afd64c4a8c520410331416b9f780920108b6b4d89ce603c1")
    keccak = pinned(VM / "src/keccak.rs", "40242202fb0fd0234ae472b5ea42edf64f8a56581a50c1256f4ab53da63ca330")
    pinned(BRIDGE / "NativeVm/Model/Program/Prepare.lean",
           "d56dd0ed3f16532a0e28c34579371fecb60ce53ca6ca069eec055bab8ba1ccfc")
    pinned(REPO / "formal/Spec/Keccak.lean", "0f7e0acfcebef0fe94e147588ca8f1e2d0515a1fa3fc40371052d0cd8fad97cc")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        word_files(tmp)
        check_lean(tmp)
        check_host(tmp, program, keccak)
        verify(root, cache, tmp, program, keccak, tmp)


if __name__ == "__main__":
    main()
