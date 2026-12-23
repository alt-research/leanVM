#!/usr/bin/env python3
"""Check the block membership proof against the official model and hosted Rust."""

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


def pinned(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"{path.name} changed. Review the grouping loop and block membership model before updating the pin.")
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


def grouped(source):
    # Keep the pinned constructor and entire loop, including their original indentation.
    start = source.index("        let mut members = BTreeMap", source.index("pub fn prepare("))
    end = source.index("        let mut members: Vec", start)
    return """#![targets("x86_64-linux")]
use std::collections::BTreeMap;

#[total]
pub fn grouped(block: &[u64]) -> BTreeMap<u64, Vec<u64>>
    ensures { specs.Result block.now result }
{
""" + source[start:end] + """    members
}
"""


def check_rattle(root, cache, tmp, source):
    tool = root / "build/rattle"
    args = ["--crate-name", "members", "--threads", "4", *logic_args(root, cache)]
    libraries = "core,os,access,global,alloc,heap,std"
    for name in libraries.split(","):
        args.extend(["--contracts", cache / "library" / name / f"{name}.contracts"])
    interfaces = []
    for name in ("core", "std"):
        folder = cache / "library" / name
        interfaces.extend(["--interface", folder / f"{name}.rti", "--codegen-interface", folder / f"{name}.rtc"])

    def check(name, code, expected=(), membership=HERE / "map/Membership.antt"):
        work = tmp / name
        work.mkdir()
        program = work / "lib.rt"
        program.write_text(code)
        contracts, theorem, typing = (work / f"members.{ext}" for ext in ("contracts", "theorem", "typing"))
        subprocess.run([tool, "contracts", "--library-crates", libraries, *args, *interfaces,
                        "--antt", f"Lib.antt={HERE}/map/Spec.antt", "--output", contracts, program], check=True)
        prove = [tool, "theorem", *args, *interfaces, "--contracts", contracts,
                 "--antt", f"Lib.antt={HERE}/map/Proof.antt",
                 "--antt", f"Invariants.antt={HERE}/map/Invariants.antt",
                 "--antt", f"Membership.antt={membership}", "--output", theorem, program]
        if expected:
            result = subprocess.run(prove, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode != 1 or not all(part in result.stdout for part in expected):
                raise SystemExit(f"Expected the {name} proof to fail at its intended goal.\n{result.stdout}")
            print(f"Rattle rejected the {name} control.")
            return
        subprocess.run(prove, check=True)
        subprocess.run([tool, "typing", *args, "--output", typing, theorem], check=True)
        print("Rattle checked the loop and AnTT checked the per-key lookup and exact count.")

    code = grouped(source)
    check("original", code)
    check("zero-filter", code.replace("word != 0", "word == 0"),
          ("Proof.antt", "grind only turn", "get it.loop-position.members q ≡ cond (not (eqb x.1.now 0))"))
    check("position", code.replace("push(position as u64)", "push(0)"),
          ("Proof.antt", "it.push.ensures.value", "0 ≡ it.next.ensures.value.0.count"))
    # Exercise the separate theorem that turns the loop postcondition into an occurrence count.
    statement = (HERE / "map/Membership.antt").read_text()
    changed = tmp / "Membership.antt"
    changed.write_text(statement.replace("get_or block j 0)) 1 0", "get_or block j 0)) 2 0"))
    check("double-count", code, ("Membership.antt", "count j (indices block 0 q)", "get_or block j 0)) 2 0"),
          changed)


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
    subprocess.run([lean, "-DwarningAsError=true", HERE / "BlockMembers.lean"], check=True, env=env)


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
        check_rattle(root, cache, tmp, source)
        check_model(tmp)
        print("Lean checked the five blockMembers theorems and their axiom lists.")
        check_host(tmp)


if __name__ == "__main__":
    main()
