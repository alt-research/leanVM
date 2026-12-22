#!/usr/bin/env python3
"""Check the two word contracts, then compare the full prepared outputs."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

import check_guest
from compare_prepare import BRIDGE, FORMAL, HERE, compare, compile_model, run


RATTLE_REV = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
LIBS = "core,os,access,global,alloc,heap,std"
SRC = BRIDGE / "rustc_vm/vm/src"


def annotated_source():
    # Pin the caller too. A change to the selected indices or the length needs review.
    raw = (SRC / "program.rs").read_bytes()
    if hashlib.sha256(raw).hexdigest() != "ed250ffcaa8d43d9afd64c4a8c520410331416b9f780920108b6b4d89ce603c1":
        raise SystemExit("program.rs changed. Review iv_word and its caller before updating the pin.")
    source = raw.decode()
    start = source.index("/// The first eight bytes of")
    end = source.index("\n}", source.index("fn iv_word(", start)) + 2
    original = source[start:end]
    # Rattle accepts contracts only in .rt, where cfg(target_os) is unsupported.
    cfg = '#[cfg(not(target_os = "none"))]\n'
    if original.count(cfg) != 3:
        raise SystemExit("Expected two hosted constants and one hosted function")
    hosted = original.replace(cfg, "")
    changes = [
        ("fn iv_word(", "#[total]\npub fn iv_word("),
        ("-> u64 {", "-> u64\n    ensures { result ≡ specs.iv_word bytecode.now k }\n{"),
        ("|i: usize| match i {", "|i: usize| -> u64\n"
         "        ensures { result ≡ specs.ext bytecode.now i }\n    { match i {"),
        ("    };", "    } };"),
    ]
    annotated = hosted
    for old, new in changes:
        if annotated.count(old) != 1:
            raise SystemExit(f"Expected one occurrence of {old!r}")
        annotated = annotated.replace(old, new)
    restored = annotated
    for old, new in reversed(changes):
        restored = restored.replace(new, old)
    if restored != hosted:
        raise SystemExit("The annotations did not preserve the hosted source")
    # The pinned host preparation code only uses alloc for Vec and BTreeMap.
    # Rattle exports both from std. Keep the body of prepare unchanged.
    prefix = ('#![targets("x86_64-linux")]\n#![dialect(Rust)]\n'
              'mod data;\nmod keccak;\nextern crate std as alloc;\n')
    constants = source[source.index("pub const BLOCK_LOG"):source.index("/// A prepared program")]
    prepare = source[source.index("pub fn prepare("):]
    return prefix + constants + annotated + "\n" + prepare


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


def check_rattle(root, cache, tmp, source, control=False):
    tmp.mkdir()
    program = tmp / "lib.rt"
    program.write_text(source)
    (tmp / "keccak.rs").write_bytes((SRC / "keccak.rs").read_bytes())
    # data.rs also defines unrelated VM tables. Keep just the two hash tables.
    data = (SRC / "data.rs").read_text()
    start = data.index("pub const KECCAK_RC:")
    end = data.index("];", data.index("pub const KECCAK_RHO:", start)) + 2
    (tmp / "data.rs").write_text(data[start:end] + "\n")
    tool = root / "build/rattle"
    common = ["--threads", "4", *logic_args(root, cache)]
    libraries = []
    for name in LIBS.split(","):
        common.extend(["--contracts", cache / "library" / name / f"{name}.contracts"])
        libraries.append(cache / "library" / name / f"{name}.theorem")
    args = ["--crate-name", "native_vm", *common]
    interfaces = []
    for name in ("core", "std"):
        folder = cache / "library" / name
        interfaces.extend(["--interface", folder / f"{name}.rti", "--codegen-interface", folder / f"{name}.rtc"])
    contracts, theorem = tmp / "prep.contracts", tmp / "prep.theorem"
    run([tool, "contracts", "--library-crates", LIBS, *args, *interfaces,
         "--antt", f"Lib.antt={HERE}/specs/Lib.antt", "--output", contracts, program])
    prove = [tool, "theorem", *args, *interfaces, "--contracts", contracts,
             "--antt", f"Lib.antt={HERE}/proofs/Lib.antt", "--output", theorem, program]
    if control:
        result = subprocess.run(prove, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode != 1 or "goal returns" not in result.stdout or "specs.iv_word" not in result.stdout:
            raise SystemExit(f"Expected the iv_word return contract to fail.\n{result.stdout}")
        return
    run(prove)
    typing = tmp / "prep.typing"
    run([tool, "typing", *args, "--output", typing, theorem])
    interface = tmp / "native_vm.rti"
    run([tool, "interface", "--crate-name", "native_vm", *interfaces,
         "--output", interface, "--codegen-output", tmp / "native_vm.rtc", program])
    main = tmp / "show_program.theorem"
    run([tool, "theorem", "--crate-name", "show_program", *common, *interfaces, "--interface", interface,
         "--contracts", contracts, "--output", main, HERE / "prepare.rs"])
    exe = tmp / "show_program.verdict"
    run([tool, "verdict", "--crate-name", "show_program", "--threads", "4", "--output", exe,
         *logic_args(root, cache, "linux_"), *libraries, typing, main])
    return exe


def corpus(tmp):
    # The proof rates give distinct proofs for the same bytecode.
    fixtures = tmp / "fixtures"
    fixtures.mkdir()
    manifest = FORMAL / "Proofs/lean_vm/scripts/Cargo.toml"
    run(["cargo", "run", "--locked", "--offline", "--release", "--manifest-path", manifest,
         "-p", "leanvm-export-rust", "--", FORMAL.parent, "fixtures", fixtures, "--corpus"],
        env=dict(os.environ, CARGO_TARGET_DIR=str(tmp / "export")), stderr=subprocess.STDOUT)
    if len(list(fixtures.glob("*/bytecode.bin"))) != 88:
        raise SystemExit("Expected 88 generated fixtures. Review the corpus before updating this count.")
    return fixtures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rattle", type=Path, required=True, help="root of the Rattle checkout")
    parser.add_argument("--cache", type=Path, help="trusted Bazel output with bazel/ and library/ subdirectories")
    samples = parser.add_mutually_exclusive_group()
    samples.add_argument("--fixtures", type=Path, help="include each */bytecode.bin in this directory")
    samples.add_argument("--full", action="store_true", help="generate the official corpus and check the real guest")
    args = parser.parse_args()
    root = args.rattle.resolve() / "rattle"
    cache = (args.cache or root / "bazel-bin").resolve()
    if run(["git", "-C", root, "rev-parse", "HEAD"]).strip() != RATTLE_REV:
        raise SystemExit(f"Expected Rattle {RATTLE_REV}")
    run(["cmp", cache / "rattle", root / "build/rattle"])
    source = annotated_source()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        lean, env = compile_model(tmp)
        run([lean, "-DwarningAsError=true", HERE / "IvWord.lean"], env=env)
        print("Lean: ivWords_size and ivWords_entry checked")
        exe = check_rattle(root, cache, tmp / "real", source)
        print("Rattle: iv_word contract and preparation executable verdict checked")
        wrong = source.replace("ext(k) << 8", "ext(k) << 7")
        check_rattle(root, cache, tmp / "control", wrong, control=True)
        print("Control: changing the shift from 8 to 7 failed the return contract")
        compare(tmp, corpus(tmp) if args.full else args.fixtures, lean, env, exe)
        if args.full:
            check_guest.check(exe)


if __name__ == "__main__":
    main()
