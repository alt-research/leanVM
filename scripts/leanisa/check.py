#!/usr/bin/env python3
"""Prove serial SET, XOR, MUL and their compositions, then run the checked examples."""

import argparse
import hashlib
import re
from pathlib import Path
import subprocess
import tempfile

from extract import HERE, source, unique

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


def proof_files(directory, reject):
    for name in ("Lib", "Address", "Witness", "Refinement", "Budget", "XorWitness", "Xor", "Access", "Composition",
                 "Arithmetic", "Karatsuba", "Invariants", "MulWitness", "Mul", "MulBudget", "Solve", "Triple"):
        path = HERE / f"proofs/{name}.antt"
        if reject in STATEMENTS:
            module, start, before, after, _ = STATEMENTS[reject]
            if name == module:
                header, statement = path.read_text().split(start)
                if before not in statement:
                    raise SystemExit(f"Missing control site for {reject}")
                path = directory / f"{name}.antt"
                path.write_text(header + start + statement.replace(before, after, 1))
        yield from ["--antt", f"{name}.antt={path}"]


def prove(root, cache, directory, code, reject=None, compare=False):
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
                    "--antt", f"Lib.antt={HERE}/specs/Lib.antt",
                    "--antt", f"Arithmetic.antt={HERE}/specs/Arithmetic.antt", "--output", contracts, program], check=True)
    check = [tool, "theorem", *crate, *interfaces, "--contracts", contracts,
             *proof_files(directory, reject), "--output", theorem, program]
    if reject:
        result = subprocess.run(check, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject in STATEMENTS:
            module, _, _, _, error = STATEMENTS[reject]
            expected = (error, f"{module}.antt")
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
    def link(name, driver, *proofs):
        harness = directory / f"{name}.theorem"
        subprocess.run([tool, "theorem", "--crate-name", name, *args, *interfaces,
                        "--interface", interface, "--contracts", contracts, *proofs,
                        "--output", harness, HERE / driver], check=True)
        exe = directory / f"{name}.verdict"
        subprocess.run([tool, "verdict", "--crate-name", name, "--threads", "4",
                        *logic_args(root, cache, "linux_"), "--output", exe, *libraries, typing, harness], check=True)
        return exe

    exe = link("example", "main.rt", "--antt", f"Lib.antt={HERE}/proofs/Example.antt")
    subprocess.run([exe], check=True)
    print(f"SET, XOR, MUL and compositions passed, example verdict SHA-256 {hashlib.sha256(exe.read_bytes()).hexdigest()}")
    if compare:
        import compare_arithmetic
        compare_arithmetic.run(link("field_driver", "field_driver.rs"))


# Change one site in a temporary copy. A parser or tool failure is not a pass.
def change_function(code, function, original, altered):
    name = function.split("-")[-1]
    signature = unique(code, rf"^( *)(?:pub )?fn {name}\(")
    start = signature.end()
    end = code.index("\n" + signature.group(1) + "}", start)
    body = code[start:end]
    if body.count(original) != 1:
        raise SystemExit(f"Expected a single control site for {original} in {name}")
    return code[:start] + body.replace(original, altered) + code[end:]


CONTROLS = [
    ("run_at", "<= u64::from(MAX_CELLS)", "< u64::from(MAX_CELLS)"),
    ("impl-Mem-store", "s == State::Written && c.word != v", "s == State::Written"),
    ("impl-Mem-bump", "c.count = count + 1;", "c.count = count;"),
    ("from_scalar", "F192::new(value.c0, value.c1, value.c2)", "F192::new(value.c2, value.c1, value.c0)"),
    ("dispatch-step", "at(fp, o)?", "at(0, o)?"),
    ("dispatch-step", "bytecode_read,", "bytecode_read: 0,"),
    ("dispatch-step", "pc += 1;", "pc += 2;"),
    ("impl-Mem-read", "if fresh {", "if !fresh {"),
    ("impl-F192-add", "c2: self.c2 ^ rhs.c2", "c2: self.c2 ^ rhs.c1"),
    ("dispatch-xor_step", "va.add(vb)", "va.add(va)"),
    ("dispatch-xor_step", "let (vb, rb) = m.read(ab);", "let (vb, rb) = m.read(aa);"),
    ("dispatch-xor_step", "rc,", "rc: rb,"),
    ("dispatch-set_xor", "counts, next, frame, a, b, c, done", "counts, pc, frame, a, b, c, done"),
    ("kmul_bits", "shifted ^ 0x1b", "shifted ^ 0x19"),
    ("kinv", "kmul(sq_n(t48, 12), t12)", "kmul(sq_n(t48, 12), t6)"),
    ("impl-F192-2-mul", "p0 ^ e3", "p1 ^ e3"),
    ("dispatch-infer", "Fault::BackSolveThroughZero", "Fault::Conflict"),
    ("dispatch-infer", "vc.mul(vk.inv())", "vc.mul(vk)"),
    ("dispatch-mul_step", "va.mul(vb)", "va.add(vb)"),
    ("dispatch-mul_step", "rc,", "rc: rb,"),
    ("dispatch-set_xor_mul", "counts, next, frame, a, b, c, done", "counts, pc, frame, a, b, c, done"),
]

STATEMENTS = {
    "set-correct": ("Refinement", "pub set-correct :", "image (fp + o) ≡ (k.c0, k.c1, k.c2)",
                    "image (fp + o) ≡ (k.c2, k.c1, k.c0)", "expected type `image (fp + o) ≡ (k.c2, k.c1, k.c0)`"),
    "xor-iff": ("XorWitness", "pub xor-iff :", "image c ≡ xor (image a) (image b)",
                "image c ≡ xor (image a) (image a)", "expected type"),
    "supplied-pair": ("Composition", "pub supplied-pair :", "pc + 2", "pc + 1", "expected type"),
    "set-xor-mul-iff": ("MulWitness", "pub set-xor-mul-iff :", "image c ≡ product (image a) (image b)",
                        "image c ≡ product (image a) (image a)", "expected type"),
    "supplied-triple": ("Triple", "pub supplied-triple :", "pc + 3", "pc + 2", "pc + 2 + 1 ≡ pc + 2"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rattle", type=Path, required=True, help="root of the Rattle checkout")
    parser.add_argument("--cache", type=Path, help="trusted Bazel output containing bazel/ and library/")
    parser.add_argument("--rust", action="store_true", help="also compare native arithmetic and run the Rust tests")
    args = parser.parse_args()
    root = args.rattle.resolve() / "rattle"
    cache = (args.cache or root / "bazel-bin").resolve()
    if subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip() != RATTLE_REV:
        raise SystemExit(f"Expected Rattle {RATTLE_REV}")
    subprocess.run(["cmp", cache / "rattle", root / "build/rattle"], check=True)
    code = source()
    with tempfile.TemporaryDirectory(prefix="leanisa-") as temp:
        tmp = Path(temp)
        prove(root, cache, tmp / "official", code, compare=args.rust)
        for index, (function, original, altered) in enumerate(CONTROLS):
            mutant = change_function(code, function, original, altered)
            prove(root, cache, tmp / f"control-{index}", mutant, function)
            print(f"Rejected by {function}: {altered.strip()}")
        for name, (_, _, _, altered, _) in STATEMENTS.items():
            prove(root, cache, tmp / name, code, name)
            print(f"Rejected by {name}: {altered}")
    if args.rust:
        import check_rust
        check_rust.main()


if __name__ == "__main__":
    main()
