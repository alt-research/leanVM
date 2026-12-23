#!/usr/bin/env python3
"""Check the canonical block encoding against the official model and hosted Rust."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[2] / "formal"
BRIDGE = FORMAL / "Bridge"
VM = BRIDGE / "rustc_vm/vm"
RATTLE = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
PREREQUISITES = [
    ("794d6858c1343d985ce4af1edd7c36a1037f2d58", "scripts/rattle/positions/PackPositions.lean",
     "0c4f1efe9d6eb807e24774fec53587377af433ff248ec7721a2c4afc7f0f748f"),
    ("274fd511392de7fadaa166cf60e460e83ebf0be9", "scripts/rattle/members/BlockMembers.lean",
     "937d4fde0c8d9f375139ccdabfae1fca855b07497457f11cc05fa072190934ee"),
]


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"{path.name} changed. Review the block encoding and model before updating the pin.")
    return data.decode()


def logic_args(root, cache):
    # Use the same AnTT library order as the Rattle build.
    manifest = cache / "bazel/logic.hashes"
    paths = dict(std="antt/lib", native="antt/lib/native", text="antt/lib/native-text",
                 reals="antt/lib/reals", collections="antt/port/collections", seplogic="antt/port/seplogic")
    rules = (root / "bazel/BUILD.bazel").read_text()
    for folder, name in re.findall(r'"//(logic/[^"]+)": "([^"]+)"', rules):
        paths[name] = folder
    paths["RattleCallTable"] = "build/call-table"
    yield from ["--logic-hashes", manifest, "--checked-logic", cache / "bazel/checked_logic"]
    for line in manifest.read_text().splitlines():
        name = line.split()[0]
        yield from ["--logic", f"{name}={root / paths[name] / 'src'}"]


def extract(source, mode):
    # Copy a contiguous slice of prepare. Both versions start with an arbitrary output prefix.
    packed = re.search(r"^const PACKED: u64 = \d+;$", source, re.MULTILINE).group()
    begin = source.index("        let mut members: Vec", source.index("pub fn prepare("))
    end = source.index("\n    }\n    out\n", begin)
    if mode == "map":
        dialect = "use std::collections::BTreeMap;"
        kind = "BTreeMap<u64, Vec<u64>>"
        precondition = "    requires { specs.Valid members }\n"
    else:
        begin = source.index("        out.push(members.len()", begin, end)
        dialect = "#![dialect(Rust)]"
        kind = "Vec<(u64, Vec<u64>)>"
        precondition = ""
    return f"""#![targets("x86_64-linux")]
{dialect}
{packed}
#[total]
pub fn emit(out: &mut Vec<u64>, members: {kind})
{precondition}    ensures {{ specs.Encoded members out.old out.new }}
{{
{source[begin:end]}
}}
"""


def check_rattle(root, cache, tmp, source):
    tool = root / "build/rattle"
    args = ["--crate-name", "encoding", "--threads", "4", *logic_args(root, cache)]
    libraries = "core,os,access,global,alloc,heap,std"
    for name in libraries.split(","):
        args.extend(["--contracts", cache / "library" / name / f"{name}.contracts"])
    interfaces = []
    for name in ("core", "std"):
        folder = cache / "library" / name
        interfaces.extend(["--interface", folder / f"{name}.rti", "--codegen-interface", folder / f"{name}.rtc"])

    def check(mode, name, code, expected=(), order=None):
        work = tmp / name
        work.mkdir()
        program = work / "lib.rt"
        program.write_text(code)
        order = order or HERE / mode / "Order.antt"
        contracts, theorem, typing = (work / f"encoding.{ext}" for ext in ("contracts", "theorem", "typing"))
        subprocess.run([tool, "contracts", "--library-crates", libraries, *args, *interfaces,
                        "--antt", f"Lib.antt={HERE}/Spec.antt", "--antt", f"Order.antt={order}",
                        "--output", contracts, program], check=True)
        prove = [tool, "theorem", *args, *interfaces, "--contracts", contracts,
                 "--antt", f"Lib.antt={HERE}/Proof.antt", "--antt", f"Initial.antt={HERE}/{mode}/Initial.antt",
                 "--antt", f"Invariants.antt={HERE}/Invariants.antt", "--output", theorem, program]
        if expected:
            result = subprocess.run(prove, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode != 1 or not all(part in result.stdout for part in expected):
                raise SystemExit(f"Expected the {name} mutation to fail at its intended goal.\n{result.stdout}")
            print(f"Rejected the {name} mutation.")
            return
        subprocess.run(prove, check=True)
        subprocess.run([tool, "typing", *args, "--output", typing, theorem], check=True)
        print(f"Rattle checked {name}.")

    full, writer = extract(source, "map"), extract(source, "vector")
    check("map", "map-to-stream", full)
    check("vector", "rust-writer", writer)
    check("map", "wrong-key", full.replace("|(_, at)| at.len()", "|(word, _)| *word"),
          ("Initial.antt", "it.sort_by_key.ensures.sorts", "result ≡ length"))
    reversed_tie = tmp / "Order.antt"
    reversed_tie.write_text((HERE / "map/Order.antt").read_text().replace("x.0 < y.0", "y.0 < x.0"))
    check("map", "reversed-tie", full, ("Initial.antt", "y.0 < x.0", "x.0 < y.0"), reversed_tie)
    check("vector", "group-count", writer.replace("members.len() as u64", "0"),
          ("Initial.antt", "it.borrow-push.new", "length it.args.members"))
    check("vector", "position-count", writer.replace("at.len() as u64", "0"),
          ("Proof.antt", "it.borrow-extend.new", "length it.in-Some.field-0.1"))
    check("vector", "padding", writer.replace(".fold(0,", ".fold(1,"),
          ("Proof.antt", "called.lower.rev.result record {} 0", "called.lower.rev.result record {} 1"))


def prerequisites(tmp):
    # Reuse the earlier lemmas without requiring their branches to have merged.
    for commit, path, digest in PREREQUISITES:
        src = FORMAL.parent / path
        if src.is_file():
            data = src.read_bytes()
        else:
            result = subprocess.run(["git", "cat-file", "blob", f"{commit}:{path}"], cwd=FORMAL.parent,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            if result.returncode:
                raise SystemExit(f"Missing {commit}:{path}. Fetch the two prerequisite commits in README.md.")
            data = result.stdout
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Review changes to {path} before updating its pin.")
        (tmp / src.name).write_bytes(data)


def check_model(tmp):
    lean = os.environ.get("LEAN_BIN", "lean")
    version = (BRIDGE / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {version}," not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit(f"Expected Lean {version}")
    env = dict(os.environ, LEAN_PATH=str(tmp))
    for root, module in [(FORMAL, "Spec/Keccak"), (BRIDGE, "NativeVm/Model/Program/Prepare"),
                         (tmp, "PackPositions"), (tmp, "BlockMembers"), (HERE, "Order"), (HERE, "Decode")]:
        output = tmp / f"{module}.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-DwarningAsError=true", "-R", root, "-o", output, root / f"{module}.lean"],
                       check=True, env=env)
    subprocess.run([lean, "-DwarningAsError=true", HERE / "Encoding.lean"], check=True, env=env)


def check_host(tmp):
    subprocess.run(["cargo", "build", "--offline", "--locked", "--release", "--manifest-path",
                    VM / "Cargo.toml", "--target-dir", tmp], check=True)
    tests = tmp / "cases"
    subprocess.run(["rustc", "--edition=2024", "--test", "-Dwarnings", "-O", HERE / "cases.rs", "--extern",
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
        prerequisites(tmp)
        check_rattle(root, cache, tmp, source)
        check_model(tmp)
        print("Lean checked canonical order, exact counts, decoding and suffix preservation.")
        check_host(tmp)


if __name__ == "__main__":
    main()
