#!/usr/bin/env python3
"""Check the prepared aggregation guest against its verifier IV and the original bytecode."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def check(driver=None):
    with tempfile.TemporaryDirectory() as tmp:
        env = os.environ.copy()
        env.setdefault("CARGO_TARGET_DIR", tmp)
        # The two libraries have separate Cargo workspaces. Use the actual artifact paths
        # reported by Cargo for this build, including the transitive dependencies.
        paths = set()
        libraries = {}
        for manifest in ("crates/aggregation/Cargo.toml", "formal/Bridge/rustc_vm/vm/Cargo.toml"):
            cmd = [
                "cargo", "build", "--release", "--locked", "--offline", "--lib",
                "--manifest-path", manifest, "--message-format=json-render-diagnostics",
            ]
            output = subprocess.check_output(cmd, cwd=ROOT, env=env, text=True)
            for line in output.splitlines():
                item = json.loads(line)
                if item["reason"] == "compiler-artifact":
                    for file in item["filenames"]:
                        paths.add(Path(file).parent)
                        if file.endswith(".rlib"):
                            libraries[item["target"]["name"]] = file

        exe = Path(tmp) / "guest"
        cmd = ["rustc", "--edition=2024", "--test", "-O", HERE / "guest.rs", "-o", exe]
        for name in ("aggregation", "native_vm"):
            cmd.extend(["--extern", f"{name}={libraries[name]}"])
        for path in sorted(paths):
            cmd.extend(["-L", f"dependency={path}"])
        subprocess.run(cmd, cwd=ROOT, env=env, check=True)
        if driver is not None:
            env["LEANVM_TEST_GUEST_DIR"] = tmp
        else:
            env.pop("LEANVM_TEST_GUEST_DIR", None)
        subprocess.run([exe, "--show-output"], cwd=ROOT, env=env, check=True)
        if driver is not None:
            with (Path(tmp) / "input").open("rb") as source:
                output = subprocess.check_output([driver], stdin=source)
            if output != (Path(tmp) / "expected").read_bytes():
                raise SystemExit("The Rattle driver disagrees with native_vm::prepare for the aggregation guest")
            print("Aggregation guest: Rust and Rattle produced identical prepared words")


if __name__ == "__main__":
    check()
