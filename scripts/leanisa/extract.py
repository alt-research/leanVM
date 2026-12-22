"""Select the serial SET and XOR paths and their callees from the pinned Rust tree."""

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
    # Specialize the shared Xor/Mul arm at is_xor = true. Keep the
    # original read order and make the call to F192::add explicit.
    arm = unique(executor, r"^            Op::Xor .*? => \{[\s\S]*?^            \}$").group()
    address = unique(arm, r"^                let \(aa, ab, ac\) = .*;$").group()
    reads = unique(arm, r"^                let \(va, ra\) =[\s\S]*?^                \};$").group()
    addition = unique(reads, r"if is_xor \{ va \+ vb \} else \{ va \* vb \}").group()
    emit = unique(arm, r"^                if is_xor \{\n([\s\S]*?)^                \} else \{").group(1)
    advance = unique(arm, r"^                pc \+= 1;$").group()
    parts["xor_dispatch"] = "\n".join([address, reads.replace(addition, "va.add(vb)"), emit.rstrip(), advance])
    for name, fragment in parts.items():
        marker = f"@{name}@"
        if template.count(marker) != 1:
            raise ValueError(f"Expected one slot for {name}")
        template = template.replace(marker, fragment)
    return template


if __name__ == "__main__":
    print(source(), end="")
