#!/usr/bin/env python3
"""Compare native_vm::prepare with NativeVm.Model.prepare on the same bytecode words."""

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
BRIDGE = FORMAL / "Bridge"


def programs(fixtures):
    yield "empty", []
    yield "zeros", [0] * 9
    yield "unsigned", [2**64 - 1, 2**63, 1, 0x0123456789ABCDEF]
    yield "equal counts", [7, 2, 3, 2, 0, 7, 3]
    yield "positions", [7, 1, 7, 0, 7, 2, 7, 1, 7, 3, 2, 2]
    # The tag takes nine bytes. The first hash block ends inside word sixteen.
    for n in (15, 16, 17):
        yield f"padding {n}", list(range(1, n + 1))
    # The same value ends one block and starts the next at position zero.
    yield "block boundary", [9] + [0] * (2**13 - 2) + [9, 9]
    if fixtures is not None:
        paths = sorted(fixtures.glob("*/bytecode.bin"))
        if not paths:
            raise SystemExit(f"No */bytecode.bin files in {fixtures}")
        for path in paths:
            data = path.read_bytes()
            if len(data) % 8:
                raise SystemExit(f"Incomplete bytecode word in {path}")
            yield path.parent.name, struct.unpack(f"<{len(data) // 8}Q", data)


def run(command, **kwargs):
    try:
        return subprocess.run(command, cwd=HERE, check=True, text=True, stdout=subprocess.PIPE, **kwargs).stdout
    except FileNotFoundError as error:
        raise SystemExit(f"Missing executable {error.filename}") from error
    except subprocess.CalledProcessError as error:
        raise SystemExit(f"{error}\n{error.stdout}") from error


def compile_model(tmp):
    lean = os.environ.get("LEAN_BIN", "lean")
    version = (BRIDGE / "lean-toolchain").read_text().strip().split(":v")[1]
    actual = run([lean, "--version"])
    if f"version {version}," not in actual:
        raise SystemExit(f"Expected Lean {version}, got {actual.strip()}")
    env = dict(os.environ, LEAN_PATH=str(tmp))
    for root, module in [(FORMAL, "Spec/Keccak"), (BRIDGE, "NativeVm/Model/Program/Prepare")]:
        output = tmp / f"{module}.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        run([lean, "-R", root, "-o", output, root / f"{module}.lean"], env=env)
    return lean, env


def rust_output(tmp, inputs):
    manifest = BRIDGE / "rustc_vm/vm/Cargo.toml"
    run(
        ["cargo", "build", "--release", "--locked", "--offline", "--manifest-path", manifest],
        env=dict(os.environ, CARGO_TARGET_DIR=str(tmp)),
    )
    exe = tmp / "prepare"
    library = tmp / "release/libnative_vm.rlib"
    run(["rustc", "--edition=2024", "-O", HERE / "prepare.rs", "-o", exe, "--extern", f"native_vm={library}"])
    return run([exe], input=inputs)


def compare(tmp, fixtures, lean, env, verdict=None):
    cases = list(programs(fixtures))
    inputs = "".join(" ".join(map(str, words)) + "\n" for _, words in cases)
    outputs = {
        "Lean": run([lean, "--run", HERE / "Prepare.lean"], input=inputs, env=env),
        "Rust": rust_output(tmp, inputs),
    }
    if verdict is not None:
        outputs["Rattle"] = run([verdict], input=inputs)
    reference = []
    for tool, output in outputs.items():
        rows = output.splitlines()
        if len(rows) != len(cases):
            raise SystemExit(f"Expected {len(cases)} lines, got {len(rows)} from {tool}")
        for index, ((name, _), row) in enumerate(zip(cases, rows)):
            words = json.loads(row)
            if tool == "Lean":
                reference.append(words)
                continue
            expected = reference[index]
            if len(expected) != len(words):
                raise SystemExit(f"{name} length mismatch: Lean {len(expected)}, {tool} {len(words)}")
            for i, (a, b) in enumerate(zip(expected, words)):
                if a != b:
                    raise SystemExit(f"{name} word {i} mismatch: Lean {a}, {tool} {b}")
    distinct = len({tuple(words) for _, words in cases})
    print(f"prepare: {', '.join(outputs)} agree on {len(cases)} cases, "
          f"{distinct} distinct inputs, {sum(map(len, reference))} output words")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixtures", type=Path, help="include each */bytecode.bin in this directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        lean, env = compile_model(tmp)
        compare(tmp, args.fixtures, lean, env)


if __name__ == "__main__":
    main()
