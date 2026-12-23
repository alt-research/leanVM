"""Materialize the pinned proof inputs and check the source boundaries of prepare."""

import hashlib
import importlib.util
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
BRIDGE = REPO / "formal/Bridge"
VM = BRIDGE / "rustc_vm/vm"


def checked(data, digest, label):
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Review the changes to {label} before updating the pin.")
    return data


def inputs(dest):
    # Read local files after a merge, or the exact Git objects before it.
    # In particular, check the extractor bytes before importing any Python.
    commit = None
    for line in (HERE / "inputs.txt").read_text().splitlines():
        if re.fullmatch("[0-9a-f]{40}", line):
            commit = line
            continue
        path, digest = line.split()
        if not commit or Path(path).is_absolute() or ".." in Path(path).parts:
            raise SystemExit(f"Invalid prerequisite path or missing revision for {path}")
        src = REPO / "scripts/rattle" / path
        if src.is_file():
            data = src.read_bytes()
        else:
            obj = f"{commit}:scripts/rattle/{path}"
            p = subprocess.run(["git", "--no-replace-objects", "cat-file", "blob", obj],
                               capture_output=True, cwd=REPO)
            if p.returncode:
                raise SystemExit(f"Missing {obj}. Fetch the prerequisites listed in README.md.")
            data = p.stdout
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(checked(data, digest, path))


def load(path):
    spec = importlib.util.spec_from_file_location(path.parent.name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sources(deps, driver):
    def pinned(path, digest):
        return checked(path.read_bytes(), digest, path.name).decode()

    program = pinned(VM / "src/program.rs", "ed250ffcaa8d43d9afd64c4a8c520410331416b9f780920108b6b4d89ce603c1")
    keccak = pinned(VM / "src/keccak.rs", "40242202fb0fd0234ae472b5ea42edf64f8a56581a50c1256f4ab53da63ca330")
    data = pinned(VM / "src/data.rs", "e3108b3c57a04b5fd304a9bab4b4e4d818f8c852b9d6ee23a2400b6b839085ce")
    pinned(BRIDGE / "NativeVm/Model/Program/Prepare.lean",
           "d56dd0ed3f16532a0e28c34579371fecb60ce53ca6ca069eec055bab8ba1ccfc")
    pinned(REPO / "formal/Spec/Keccak.lean", "0f7e0acfcebef0fe94e147588ca8f1e2d0515a1fa3fc40371052d0cd8fad97cc")

    h = load(deps / "header/verify.py")
    header = h.caller(program)
    grouped = load(deps / "members/check.py").grouped(program)
    writer = load(deps / "encoding/check.py").extract(program, "map")

    # Split at statement boundaries and check that expanding the three helper calls
    # recovers the entire executable part of prepare, including the final return.
    body = program[h.unique(program, "    let n = bytecode.len();"):]
    start = h.unique(body, "    for block in bytecode.chunks(")
    first = h.unique(body, "        let mut members = BTreeMap")
    second = h.unique(body, "        let mut members: Vec")
    end = h.unique(body, "    }\n    out\n}")
    loop = body[start:first].rstrip()
    request = body[:start].rstrip()
    call = "crate::keccak::keccak256_words("
    original_header = h.replace_once(header, "response(n + 2,", call + "n + 2,")
    original_header = h.replace_once(original_header, ", bytecode, digest).to_vec();", ").to_vec();")
    for part, unit in [(request, original_header), (body[first:second], grouped), (body[second:end], writer)]:
        h.unique(unit, part)
    block_log = re.search(r"^pub const BLOCK_LOG: usize = \d+;$", program, re.MULTILINE).group()
    outer = (HERE / "prepare.rt.in").read_text()
    for marker, value in [("@block_log@", block_log), ("@loop@", loop), ("@finish@", body[end:].rstrip())]:
        outer = h.replace_once(outer, marker, value)
    expanded = outer[h.unique(outer, "    let mut out = "):]
    expanded = h.replace_once(expanded, "    let mut out = native_vm::header(bytecode, digest);", request)
    expanded = h.replace_once(expanded, "        let groups = members::grouped(block);\n", body[first:second])
    expanded = h.replace_once(expanded, "        encoding::emit(&mut out, groups);\n", body[second:end])
    if expanded != body:
        raise SystemExit("The factored traversal no longer expands to prepare.")

    # The driver computes the supplied digest with the real hosted code. Its
    # result is tested separately from the theorem over an arbitrary reply.
    driver.mkdir()
    begin = h.unique(program, "/// The first eight bytes of")
    callback = program[begin:h.unique(program, "/// The prepared words of `bytecode`")]
    digest = request[h.unique(request, call):h.unique(request, ".to_vec();")]
    code = h.replace_once((HERE / "driver.rs.in").read_text(), "@callback@", callback.rstrip())
    (driver / "main.rs").write_text(h.replace_once(code, "@request@", digest))
    (driver / "keccak.rs").write_text(keccak)
    tables = data[data.index("pub const KECCAK_RC:"):data.index("];", data.index("pub const KECCAK_RHO:")) + 2]
    (driver / "data.rs").write_text(tables + "\n")
    return header, h.padding(keccak), grouped, writer, outer
