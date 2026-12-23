#!/usr/bin/env python3
"""Check the packed position word against the official model and hosted Rust."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

from verify import verify

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2] / "formal"
BRIDGE = FORMAL / "Bridge"
VM = BRIDGE / "rustc_vm/vm"
RATTLE = "3237c1496bb7566637d2bacf51c67d8c984d4e56"


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"{path.name} changed. Review the packing operation before updating the pin.")
    return data.decode()


def check_model(tmp):
    lean = os.environ.get("LEAN_BIN", "lean")
    version = (BRIDGE / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {version}," not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit(f"Expected Lean {version}")
    env = dict(os.environ, LEAN_PATH=str(tmp))
    for root, module in [(FORMAL, "Spec/Keccak"), (BRIDGE, "NativeVm/Model/Program/Prepare")]:
        output = tmp / f"{module}.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-R", root, "-o", output, root / f"{module}.lean"], check=True, env=env)
    subprocess.run([lean, "-DwarningAsError=true", HERE / "PackPositions.lean"], check=True, env=env)


def check_host(tmp):
    subprocess.run(["cargo", "build", "--offline", "--locked", "--release", "--manifest-path",
                    VM / "Cargo.toml", "--target-dir", tmp], check=True)
    tests = tmp / "cases"
    subprocess.run(["rustc", "--edition=2024", "--test", "-O", HERE / "cases.rs", "--extern",
                    f"native_vm={tmp}/release/libnative_vm.rlib", "-o", tests], check=True)
    subprocess.run([tests], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rattle", type=Path, required=True, help="root of the Rattle checkout")
    parser.add_argument("--cache", type=Path, help="trusted Bazel output with bazel/ and library/")
    args = parser.parse_args()
    root = args.rattle.resolve() / "rattle"
    cache = (args.cache or root / "bazel-bin").resolve()
    if subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip() != RATTLE:
        raise SystemExit(f"Expected Rattle {RATTLE}")
    subprocess.run(["cmp", cache / "rattle", root / "build/rattle"], check=True)
    source = pinned(VM / "src/program.rs", "ed250ffcaa8d43d9afd64c4a8c520410331416b9f780920108b6b4d89ce603c1")
    pinned(BRIDGE / "NativeVm/Model/Program/Prepare.lean",
           "d56dd0ed3f16532a0e28c34579371fecb60ce53ca6ca069eec055bab8ba1ccfc")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        verify(root, cache, tmp, source)
        print("Rattle checked the iterator fold and rejected the 15-bit shift control.")
        check_model(tmp)
        print("Lean checked the word equation, position order and zero padding.")
        check_host(tmp)


if __name__ == "__main__":
    main()
