#!/usr/bin/env python3
"""Run the SET and XOR tests inside a temporary copy of the official execution module."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    tests = (HERE / "official.rs").read_text()
    with tempfile.TemporaryDirectory(prefix="leanisa-") as directory:
        tmp = Path(directory)
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copyfile(ROOT / name, tmp / name)
        for name in (".cargo", "bench", "crates"):
            shutil.copytree(ROOT / name, tmp / name, symlinks=True, ignore=shutil.ignore_patterns("target"))
        # The trace rows and cell_at are private. Append a test module without changing the executor.
        source = tmp / "crates/prover/lean_vm_core/src/cpu/execute.rs"
        with source.open("a") as module:
            module.write("\n" + tests)
        toolchain = os.environ.get("RUSTUP_TOOLCHAIN", "nightly-2026-08-15")
        command = [
            "rustup", "run", toolchain, "cargo", "test", "--release", "--locked", "--offline",
            "-p", "lean_vm_core", "--lib", "cpu::execute::leanisa_regression::",
        ]
        result = subprocess.run(command, cwd=tmp, env=dict(os.environ, CARGO_TARGET_DIR=str(tmp / "target")),
                                text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="")
        result.check_returncode()
        count = tests.count("#[test]")
        if not count or f"test result: ok. {count} passed;" not in result.stdout:
            raise SystemExit("The Rust test harness did not run every SET and XOR test")


if __name__ == "__main__":
    main()
