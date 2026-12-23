#!/usr/bin/env python3
"""Prove the traversal and compare complete prepared programs, one input per line."""

import argparse
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from extract import BRIDGE, HERE, REPO, VM, inputs
from rattle_check import verify


def lean_proof(tmp, deps):
    lean = os.environ.get("LEAN_BIN", "lean")
    version = (BRIDGE / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {version}," not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit(f"Expected Lean {version}")
    env = dict(os.environ, LEAN_PATH=str(tmp))
    modules = [
        (REPO / "formal", "Spec/Keccak"), (BRIDGE, "NativeVm/Model/Program/Prepare"),
        (deps, "IvWord"), (deps / "positions", "PackPositions"), (deps / "members", "BlockMembers"),
        (deps / "encoding", "Order"), (deps / "encoding", "Decode"), (deps / "encoding", "Encoding"),
        (deps / "header", "Bytes"), (deps / "header", "Padding"), (deps / "header", "Header"),
        (HERE, "Composition"),
    ]
    for root, module in modules:
        output = tmp / f"{module}.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-DwarningAsError=true", "-R", root, "-o", output, root / f"{module}.lean"],
                       check=True, env=env)
    print("Lean checked the component theorems, traversal invariant and complete output.")
    return lean, env


def native_driver(tmp, deps):
    # Reuse just the two independent references. Neither calls the hosted producer.
    h = (deps / "header/cases.rs").read_text()
    e = (deps / "encoding/cases.rs").read_text()
    src = tmp / "host/src"
    src.mkdir(parents=True)
    shutil.copyfile(HERE / "native.rs", src / "main.rs")
    (src / "reference.rs").write_text(
        "use sha3::{Digest, Keccak256};\n"
        + h[h.index("fn reference("):h.index("fn check(")]
        + e[e.index("const BLOCK:"):e.index("fn first_difference(")]
    )
    host = src.parent
    (host / "Cargo.toml").write_text(f"""[package]
name = "prepare-test"
version = "0.0.0"
edition = "2024"

[dependencies]
sha3 = "=0.11.0"
native_vm = {{ package = "leanvm-native-vm", path = {json.dumps(str(VM))} }}
""")
    lock = host / "Cargo.lock"
    shutil.copyfile(REPO / "Cargo.lock", lock)
    known = {p.get("checksum") for p in tomllib.loads(lock.read_text())["package"]}
    env = dict(os.environ, CARGO_TARGET_DIR=str(host / "target"), RUSTFLAGS="-Dwarnings")
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=host, env=env,
                   stdout=subprocess.DEVNULL, check=True)
    for p in tomllib.loads(lock.read_text())["package"]:
        if "source" in p and p["checksum"] not in known:
            raise SystemExit(f"Unpinned dependency {p['name']} {p['version']}")
    subprocess.run(["cargo", "build", "--locked", "--release", "--offline"], cwd=host, env=env, check=True)
    return host / "target/release/prepare-test"


def programs():
    for size in range(5):
        yield from itertools.product((0, 5, 7, 1 << 63), repeat=size)
    # Exercise all reachable rate tails and each count modulo four.
    for size in range(1, 35):
        yield (2**64 - 1,) * size
    # Deliberately distinct adjacent blocks expose reorderings and skipped zero groups.
    width = 8192
    for size in (width - 1, width, width + 1, 2 * width - 1, 2 * width, 2 * width + 5):
        yield tuple((0, 7, 5, 7, 2**64 - 1)[(i + i // width) % 5] for i in range(size))
    yield (0,) * (width + 1)
    yield (9,) * width + (0,) * width + (5, 7, 5, 9)
    yield tuple(range(width, 0, -1))


def compare(lean, env, deps, native, verdict):
    cases = list(programs())
    data = "".join(" ".join(map(str, case)) + "\n" for case in cases)

    def run(command):
        rows = subprocess.check_output(command, input=data, text=True, env=env).splitlines()
        if len(rows) != len(cases):
            raise SystemExit(f"{command[0]} returned {len(rows)} lines for {len(cases)} programs")
        return [json.loads(row) for row in rows]

    reference = run([native])
    for name, command in [("Rattle", [verdict]), ("Lean", [lean, "--run", deps / "Prepare.lean"])]:
        for i, (want, got) in enumerate(zip(reference, run(command), strict=True)):
            if want != got:
                off = next(j for j, (a, b) in enumerate(itertools.zip_longest(want, got)) if a != b)
                raise SystemExit(f"{name} disagrees on case {i}, length {len(cases[i])}, output word {off}")
    print(f"Hosted Rust, independent reference, Rattle and Lean agree on {len(cases)} programs "
          f"({sum(map(len, reference))} output words).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rattle", required=True, type=Path, help="Rattle checkout root")
    parser.add_argument("--cache", type=Path, help="trusted Bazel outputs with bazel/ and library/")
    args = parser.parse_args()
    root = args.rattle.resolve() / "rattle"
    cache = (args.cache or root / "bazel-bin").resolve()
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        deps = tmp / "prerequisites"
        inputs(deps)
        lean, env = lean_proof(tmp, deps)
        native = native_driver(tmp, deps)
        verdict = verify(root, cache, tmp, deps)
        compare(lean, env, deps, native, verdict)


if __name__ == "__main__":
    main()
