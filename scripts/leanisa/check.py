#!/usr/bin/env python3
"""Prove SET_CONSTANT in the serial machine projection and run the checked example."""

import argparse
import hashlib
import re
from pathlib import Path
import subprocess
import tempfile

from extract import HERE, source

RATTLE_REV = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
LIBS = "core,os,access,global,alloc,heap,std"


def logic_args(root, cache, prefix=""):
    # The CLI consumes the same ordered list of AnTT libraries as Rattle's Bazel rules.
    manifest = cache / f"bazel/{prefix}logic.hashes"
    paths = dict(std="antt/lib", native="antt/lib/native", text="antt/lib/native-text",
                 reals="antt/lib/reals", collections="antt/port/collections", seplogic="antt/port/seplogic")
    rules = (root / "bazel/BUILD.bazel").read_text()
    for folder, name in re.findall(r'"//(logic/[^"]+)": "([^"]+)"', rules):
        paths[name] = folder
    paths["RattleCallTable"] = "build/call-table"
    yield from ["--logic-hashes", manifest, "--checked-logic", cache / f"bazel/checked_{prefix}logic"]
    for line in manifest.read_text().splitlines():
        name = line.split()[0]
        yield from ["--logic", f"{name}={root / paths[name] / 'src'}"]


def antt(name):
    return ["--antt", f"{name}.antt={HERE}/proofs/{name}.antt"]


def prove(root, cache, directory, code, reject=None):
    directory.mkdir()
    program = directory / "lib.rt"
    program.write_text(code)
    tool = root / "build/rattle"
    args = ["--threads", "4", *logic_args(root, cache)]
    libraries = []
    for name in LIBS.split(","):
        folder = cache / "library" / name
        args.extend(["--contracts", folder / f"{name}.contracts"])
        libraries.append(folder / f"{name}.theorem")
    interfaces = []
    for name in ("core", "std"):
        folder = cache / "library" / name
        interfaces.extend(["--interface", folder / f"{name}.rti", "--codegen-interface", folder / f"{name}.rtc"])
    crate = ["--crate-name", "leanisa", *args]
    contracts, theorem, typing = (directory / f"leanisa.{ext}" for ext in ("contracts", "theorem", "typing"))
    subprocess.run([tool, "contracts", "--library-crates", LIBS, *crate, *interfaces,
                    "--antt", f"Lib.antt={HERE}/specs/Lib.antt", "--output", contracts, program], check=True)
    refinement = HERE / "proofs/Refinement.antt"
    if reject == "set-correct":
        prefix, statement = refinement.read_text().split("pub set-correct :")
        refinement = directory / "Refinement.antt"
        statement = statement.replace("image (fp + o) ≡ (k.c0, k.c1, k.c2)",
                                      "image (fp + o) ≡ (k.c2, k.c1, k.c0)", 1)
        refinement.write_text(prefix + "pub set-correct :" + statement)
    check = [tool, "theorem", *crate, *interfaces, "--contracts", contracts,
             *antt("Lib"), *antt("Address"), *antt("Witness"), "--antt", f"Refinement.antt={refinement}",
             "--output", theorem, program]
    if reject:
        result = subprocess.run(check, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject == "set-correct":
            expected = ("expected type `image (fp + o) ≡ (k.c2, k.c1, k.c0)`", "Refinement.antt")
        else:
            expected = (f"`{reject}` has goals", "goal returns")
        if result.returncode != 1 or not all(part in result.stdout for part in expected):
            raise SystemExit(f"Expected a failed proof in {reject}.\n{result.stdout}")
        return

    subprocess.run(check, check=True)
    subprocess.run([tool, "typing", *crate, "--output", typing, theorem], check=True)
    interface = directory / "leanisa.rti"
    subprocess.run([tool, "interface", "--crate-name", "leanisa", *interfaces, "--output", interface,
                    "--codegen-output", directory / "leanisa.rtc", program], check=True)
    example = directory / "example.theorem"
    subprocess.run([tool, "theorem", "--crate-name", "example", *args, *interfaces,
                    "--interface", interface, "--contracts", contracts, "--antt", f"Lib.antt={HERE}/proofs/Example.antt",
                    "--output", example, HERE / "main.rt"], check=True)
    exe = directory / "example.verdict"
    subprocess.run([tool, "verdict", "--crate-name", "example", "--threads", "4",
                    *logic_args(root, cache, "linux_"), "--output", exe, *libraries, typing, example], check=True)
    subprocess.run([exe], check=True)
    print(f"SET_CONSTANT: contracts, theorem, typing, verdict and example passed ({hashlib.sha256(exe.read_bytes()).hexdigest()})")


# Mutate the extracted code only. An error in parsing, compiling or running a tool is not a pass.
CONTROLS = [
    ("run_at", "<= u64::from(MAX_CELLS)", "< u64::from(MAX_CELLS)"),
    ("impl-Mem-store", "s == State::Written && c.word != v", "s == State::Written"),
    ("impl-Mem-bump", "c.count = count + 1;", "c.count = count;"),
    ("from_scalar", "F192::new(value.c0, value.c1, value.c2)", "F192::new(value.c2, value.c1, value.c0)"),
    ("dispatch-step", "at(fp, o)?", "at(0, o)?"),
    ("dispatch-step", "pc += 1;", "pc += 2;"),
    ("dispatch-step", "                    bytecode_read,", "                    bytecode_read: 0,"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rattle", type=Path, required=True, help="root of the Rattle checkout")
    parser.add_argument("--cache", type=Path, help="trusted Bazel output containing bazel/ and library/")
    parser.add_argument("--rust", action="store_true", help="also run the official executor's regression cases")
    args = parser.parse_args()
    root = args.rattle.resolve() / "rattle"
    cache = (args.cache or root / "bazel-bin").resolve()
    if subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip() != RATTLE_REV:
        raise SystemExit(f"Expected Rattle {RATTLE_REV}")
    subprocess.run(["cmp", cache / "rattle", root / "build/rattle"], check=True)
    code = source()
    with tempfile.TemporaryDirectory(prefix="leanisa-") as temp:
        tmp = Path(temp)
        prove(root, cache, tmp / "official", code)
        for index, (function, original, altered) in enumerate(CONTROLS):
            if code.count(original) != 1:
                raise SystemExit(f"Unexpected number of control sites for {original}")
            prove(root, cache, tmp / f"control-{index}", code.replace(original, altered), function)
            print(f"Rejected by {function}: {altered.strip()}")
        prove(root, cache, tmp / "wrong-statement", code, "set-correct")
        print("Rejected by set-correct: reversed limbs in the witness equation")
    if args.rust:
        import check_rust
        check_rust.main()


if __name__ == "__main__":
    main()
