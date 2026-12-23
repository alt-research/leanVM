"""Select the serial SET, XOR and MUL paths from the pinned Rust tree."""

from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CRATES = ROOT / "crates"
CPU = CRATES / "prover/lean_vm_core/src/cpu"

# The tree of crates/ at leanEthereum/leanVM 652b0d5b7. Review the projection
# and bounds if the machine, ISA, row layout or field representation changes.
TREE = "8a73b0207aa2bc3dbaf753bc68eff7904c3ba3b0"


def unique(text, pattern):
    matches = list(re.finditer(pattern, text, re.MULTILINE))
    if len(matches) != 1:
        raise ValueError(f"Expected one source fragment matching {pattern!r}, got {len(matches)}")
    return matches[0]


def body(text, name, template):
    # All selected functions have a single-line signature and a closing brace
    # at the same indentation. The tree pin guards this narrow extraction.
    signature = unique(template, rf"\bfn {name}\(.*\) -> [^;\n]+$").group()
    match = unique(text, rf"^( *)(?:pub )?(?:const )?{re.escape(signature)} \{{$")
    indent = match.group(1)
    end = text.index("\n" + indent + "}", match.end())
    return indent + text[match.end() - 1:end + len(indent) + 2]


def source():
    tree = subprocess.check_output(["git", "rev-parse", "HEAD:crates"], cwd=ROOT, text=True).strip()
    if tree != TREE:
        raise SystemExit(f"Review the instruction extraction for crates tree {tree} before updating its pin")
    subprocess.run(["git", "diff", "--exit-code", "--quiet", "HEAD", "--", "crates"], cwd=ROOT, check=True)

    template = (HERE / "step.rt.in").read_text()
    executor = (CPU / "execute.rs").read_text()
    hints = (CPU / "hints.rs").read_text()
    layout = (CRATES / "verifier/src/layout.rs").read_text()
    word = (CRATES / "prover/primitives/src/field/gf2_64x3.rs").read_text()
    parts = {
        name: body(executor, name, template)
        for name in ("run_at", "cell_at", "store", "put", "bump", "put_counted", "read")
    }
    parts["from_scalar"] = body((CPU / "mod.rs").read_text(), "from_scalar", template)
    parts["new"] = body(word, "new", template)
    parts["add"] = body(word, "add", template)
    parts["log"] = "    " + unique(layout, r"^pub const MAX_STACKED_LOG: usize = .*;$").group()
    parts["constants"] = "\n".join([
        unique(hints, r"^pub\(crate\) (const MAX_CELLS: u32 = .*;)$").group(1),
        unique(executor, r"^pub\(super\) (const PAGE_LOG: usize = .*;)$").group(1),
        unique(executor, r"^pub\(super\) (const PAGE: usize = .*;)$").group(1),
    ])
    parts["fetch"] = unique(executor, r"^        let bytecode_read = \{[\s\S]*?^        \};$").group()
    parts["dispatch"] = unique(executor, r"^            Op::Set \{ o, k \} => \{[\s\S]*?^            \}$").group()
    parts["increment"] = unique(executor, r"^        steps \+= 1;$").group()
    parts["xor_fetch"] = parts["fetch"]
    parts["xor_increment"] = parts["increment"]
    # Specialize the shared arm twice. Resolve the operators to explicit
    # method calls, and keep the original order of reads, write and row.
    arm = unique(executor, r"^            Op::Xor .*? => \{[\s\S]*?^            \}$").group()
    address = unique(arm, r"^                let \(aa, ab, ac\) = .*;$").group()
    reads = unique(arm, r"^                let \(va, ra\) =[\s\S]*?^                \};$").group()
    addition = unique(reads, r"if is_xor \{ va \+ vb \} else \{ va \* vb \}").group()
    emit = unique(arm, r"^                if is_xor \{\n([\s\S]*?)^                \} else \{\n([\s\S]*?)^                \}$")
    advance = unique(arm, r"^                pc \+= 1;$").group()
    parts["xor_dispatch"] = "\n".join([address, reads.replace(addition, "va.add(vb)"), emit[1].rstrip(), advance])
    infer = unique(arm, r"^                if !is_xor && m.written\(ac\) \{[\s\S]*?^                \}$").group()
    # Factor this block into a checked helper so its postcondition can be
    # used independently of the read/read/write phase. Keep the fault kind.
    parts["infer"] = (infer.replace("!is_xor && ", "")
                      .replace("fail(Fault::BackSolveThroughZero)", "Fault::BackSolveThroughZero")
                      .replace("vc * vk.inv()", "vc.mul(vk.inv())"))
    parts["mul_fetch"] = parts["fetch"]
    parts["mul_increment"] = parts["increment"]
    parts["mul_dispatch"] = "\n".join([
        address, "                infer(m, aa, ab, ac)?;",
        reads.replace(addition, "va.mul(vb)"), emit[2].rstrip(), advance,
    ])
    template = template.replace("@arithmetic@", (HERE / "arithmetic.rt.in").read_text())
    parts["is_zero"] = body(word, "is_zero", template)
    parts["frobenius"] = body(word, "frobenius", template)
    # Use reduced products directly. Karatsuba.antt checks this fold
    # against the independent cubic and states the wide-product premise.
    _, portable = word.split("pub mod software {")
    six = unique(portable, r"^(        let \(p0, p1, p2\) = [\s\S]*?)^        F192Unreduced::from_wide\(\[(.*)\]\)$")
    parts["karatsuba"] = six[1].replace("clmul(", "kmul(") + f"        F192::new({six[2]})"
    norm = unique(word, r"^        let m = self.frobenius\(\) \* .*;\n        let norm = self \* m;$").group()
    parts["norm"] = re.sub(r" = (.*?) \* (.*?);", r" = \1.mul(\2);", norm)
    # Use the scalar verifier's addition chain instead of the CPU-specific
    # lookup tables. Keep the same conjugations and norm as the executor.
    field = (CRATES / "verifier/src/field.rs").read_text()
    chain = unique(field, r"^        let t1 = self;[\s\S]*?^        sq\(t63, 1\)$").group()
    chain = chain.replace("let t1 = self;", "let t1 = a;").replace("sq(", "sq_n(")
    parts["chain"] = re.sub(r" = (sq_n\(.*?\)) \* (t\d+);", r" = kmul(\1, \2);", chain)
    for name, fragment in parts.items():
        marker = f"@{name}@"
        if template.count(marker) != 1:
            raise ValueError(f"Expected one slot for {name}")
        template = template.replace(marker, fragment)
    return template


if __name__ == "__main__":
    print(source(), end="")
