"""Check the hosted header and the hash input framing using the Rust dialect."""

from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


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


def unique(text, marker):
    if text.count(marker) != 1:
        raise SystemExit(f"Expected one occurrence of {marker!r}")
    return text.index(marker)


def replace_once(text, old, new):
    unique(text, old)
    return text.replace(old, new)


def adapt(text, changes):
    result = text
    for old, new in changes:
        result = replace_once(result, old, new)
    restored = result
    for old, new in reversed(changes):
        restored = replace_once(restored, new, old)
    if restored != text:
        raise SystemExit("The adaptations changed the hosted source")
    return result


def render(path, **parts):
    template = (HERE / path).read_text()
    for name, code in parts.items():
        template = replace_once(template, f"@{name}@", code)
    if "@" in template:
        raise SystemExit(f"Unfilled marker in {path}")
    return template


def caller(source):
    # Use the same hosted code and contracts as the pinned word proof.
    start = unique(source, "/// The first eight bytes of")
    end = source.index("\n}", unique(source, "fn iv_word(")) + 2
    original = source[start:end]
    cfg = '#[cfg(not(target_os = "none"))]\n'
    if original.count(cfg) != 3:
        raise SystemExit("Expected two hosted constants and one hosted function")
    word = adapt(original.replace(cfg, ""), [
        ("fn iv_word(", "#[total]\npub fn iv_word("),
        ("-> u64 {", "-> u64\n    ensures { result ≡ specs.iv_word bytecode.now k }\n{"),
        ("|i: usize| match i {", "|i: usize| -> u64\n"
         "        ensures { result ≡ specs.ext bytecode.now i }\n    { match i {"),
        ("    };", "    } };"),
    ])
    # Keep all three arguments. Supply the bytecode and arbitrary reply to the contract boundary.
    prepare = source[unique(source, "pub fn prepare("):]
    start = unique(prepare, "    let n = bytecode.len();")
    end = unique(prepare, "\n    for block in ")
    request = adapt(prepare[start:end], [
        ("crate::keccak::keccak256_words(", "response("),
        (").to_vec();", ", bytecode, digest).to_vec();"),
    ])
    return render("caller/header.rt.in", iv_word=word, caller=request)


def padding(source):
    def line(prefix):
        matches = [s for s in source.splitlines() if s.startswith(prefix)]
        if len(matches) != 1:
            raise SystemExit(f"Expected one line beginning with {prefix!r}")
        return matches[0]

    # Keep the loops verbatim. The state at each boundary is arbitrary.
    body = source[unique(source, "pub fn keccak256_words("):].split("\n}", 1)[0]
    _, guard, _, blocks, outer, loops = body.split("\n", 5)
    if outer != "    for block in 0..blocks {":
        raise SystemExit("Review the full-block index bound")
    full, final = loops.split("\n        keccak_f(&mut state);\n    }\n")
    tail, digest = final.split("\n    keccak_f(&mut state);\n")
    split = unique(tail, "\n    let tail =")
    return render("padding/blocks.rt.in", state=line("pub type State ="), digest_type=line("pub type Digest ="),
                  rate=line("const RATE:"), full_guard=guard, final_guard=guard, blocks=blocks,
                  full_loop=full, final_loop=tail[:split], pad=tail[split + 1:], digest=digest)


def verify(root, cache, tmp, program, keccak, a01):
    tool = root / "build/rattle"
    common = ["--threads", "4", *logic_args(root, cache)]
    libraries = "core,os,access,global,alloc,heap,std"
    for name in libraries.split(","):
        common.extend(["--contracts", cache / "library" / name / f"{name}.contracts"])
    interfaces = []
    for name in ("core", "std"):
        folder = cache / "library" / name
        interfaces.extend(["--interface", folder / f"{name}.rti", "--codegen-interface", folder / f"{name}.rtc"])

    def check(crate, name, code, expected=()):
        work = tmp / name
        work.mkdir()
        src = work / "lib.rt"
        src.write_text(code)
        args = ["--crate-name", crate, *common]
        if crate == "native_vm":
            spec = a01 / "specs/Lib.antt"
            proofs = ["--antt", f"Lib.antt={a01}/proofs/Lib.antt"]
        else:
            spec = HERE / "padding/Spec.antt"
            proofs = ["--antt", f"Lib.antt={HERE}/padding/Proof.antt",
                      "--antt", f"Invariants.antt={HERE}/padding/Invariants.antt"]
        contracts, theorem, typing = (work / f"{crate}.{ext}" for ext in ("contracts", "theorem", "typing"))
        subprocess.run([tool, "contracts", "--library-crates", libraries, *args, *interfaces,
                        "--antt", f"Lib.antt={spec}", "--output", contracts, src], check=True)
        prove = [tool, "theorem", *args, *interfaces, "--contracts", contracts, *proofs, "--output", theorem, src]
        if expected:
            result = subprocess.run(prove, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode != 1 or not all(part in result.stdout for part in expected):
                raise SystemExit(f"Expected the {name} mutation to fail at its intended goal.\n{result.stdout}")
            print(f"Rejected the {name} mutation.")
            return
        subprocess.run(prove, check=True)
        subprocess.run([tool, "typing", *args, "--output", typing, theorem], check=True)
        print(f"Rattle checked {name}.")

    header, framing = caller(program), padding(keccak)
    check("native_vm", "header", header)
    check("padding", "framing", framing)
    for name, old, new, goal in [
        ("count", "response(n + 2,", "response(n + 1,", "response-requires-clause-count_ok"),
        ("length", "9 + 8 * n,", "8 + 8 * n,", "response-requires-clause-len_ok"),
        ("index", "iv_word(bytecode, k)", "iv_word(bytecode, 0)", "response-requires-clause-contents"),
        ("header-count", "out.push(n as u64)", "out.push(0)", "returns-clause-words"),
        ("overflow", "9 + 8 * length bytecode.now < 2 ^ 64", "8 * length bytecode.now < 2 ^ 64", "add-2-allowed"),
    ]:
        check("native_vm", name, replace_once(header, old, new), ("`header` has goals", f"goal {goal},"))
    # Include the next declaration to select the guard in the final-block wrapper.
    guard = "i < count { word(i) } else { 0 };\n    let blocks"
    for name, old, new, function, goal in [
        ("guard", guard, guard.replace("<", "<="), "absorb", "loop-k-preserved"),
        ("full-index", "RATE * block + k", "RATE * block", "full", "loop-k-preserved"),
        ("final-index", "RATE * blocks + k", "RATE * blocks", "absorb", "loop-k-preserved"),
        ("pad-first", "1 << (8 *", "2 << (8 *", "pad", "returns"),
        ("pad-last", "0x80 <<", "0x40 <<", "pad", "returns"),
        ("digest-order", "state[2], state[3]", "state[3], state[2]", "digest", "returns"),
    ]:
        check("padding", name, replace_once(framing, old, new), (f"`{function}` has goals", f"goal {goal},"))
