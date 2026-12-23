"""Compare the checked Rattle arithmetic executable with the host's leanVM primitives."""

import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def native_driver(tmp):
    env = dict(os.environ, CARGO_TARGET_DIR=str(tmp))
    env.setdefault("RUSTUP_TOOLCHAIN", "nightly-2026-08-15")
    command = [
        "cargo", "build", "--release", "--locked", "--offline", "--lib", "-p", "primitives",
        "--message-format=json-render-diagnostics",
    ]
    output = subprocess.check_output(command, cwd=ROOT, env=env, text=True)
    artifacts = [a for a in map(json.loads, output.splitlines()) if a["reason"] == "compiler-artifact"]
    paths = sorted({Path(file).parent for a in artifacts for file in a["filenames"]})
    [library] = [
        file for a in artifacts if a["target"]["name"] == "primitives"
        for file in a["filenames"] if file.endswith(".rlib")
    ]
    driver = tmp / "native.rs"
    driver.write_text("use primitives::field as leanisa;\nuse std::ops::Mul;\n" + (HERE / "field_driver.rs").read_text())
    exe = tmp / "native"
    args = ["rustc", "--edition=2024", "-O", driver, "-o", exe, "--extern", f"primitives={library}"]
    for path in paths:
        args.extend(["-L", f"dependency={path}"])
    subprocess.run(args, cwd=ROOT, env=env, check=True)
    return exe


def cases():
    zero, one = (0, 0, 0), (1, 0, 0)
    full = (2**64 - 1,) * 3
    for x in (zero, one, full):
        for y in (zero, one, full):
            yield x + y
    rng = random.Random(192)
    for bit in range(192):
        basis = [0, 0, 0]
        basis[bit // 64] = 1 << (bit % 64)
        dense = tuple(rng.getrandbits(64) for _ in range(3))
        yield tuple(basis) + dense
        yield dense + tuple(basis)
    for _ in range(32):
        yield tuple(rng.getrandbits(64) for _ in range(6))


def run(exe):
    rows = [" ".join(map(str, row)) for row in cases()]
    text = "\n".join(rows) + "\n"
    with tempfile.TemporaryDirectory(prefix="leanisa-field-") as directory:
        rust = native_driver(Path(directory))
        expected = subprocess.check_output([rust], input=text, text=True).splitlines()
        actual = subprocess.check_output([exe], input=text, text=True).splitlines()
    if len(expected) != len(rows) or len(actual) != len(rows):
        raise SystemExit(f"Expected {len(rows)} lines, got Rust {len(expected)}, Rattle {len(actual)}")
    for row, lhs, rhs in zip(rows, expected, actual):
        if len(lhs.split()) != 6 or lhs != rhs:
            raise SystemExit(f"Field mismatch on {row}, Rust {lhs}, Rattle {rhs}")
    print(f"F192 product and inverse agree on {len(rows)} operand pairs")
