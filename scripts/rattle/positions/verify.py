"""Check the hosted packing expression against a right fold over word positions."""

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


def packing_expression(source):
    matches = re.findall(r'at\.chunks\(PACKED as usize\)\.map\(\|four\| (.+)\)\);', source)
    if len(matches) != 1 or matches[0].count("w << 16") != 1:
        raise SystemExit("Expected one packing expression in prepare")
    return matches[0]


def verify(root, cache, tmp, source):
    # Lift the complete map body out of prepare, keeping the iterator and closure intact.
    code = '''#![targets("x86_64-linux")]
#![dialect(Rust)]

#[total]
pub fn pack(four: &[u64]) -> u64
    ensures { result ≡ specs.pack four.now }
{
    ''' + packing_expression(source) + '''
}
'''
    tool = root / "build/rattle"
    args = ["--crate-name", "positions", "--threads", "4", *logic_args(root, cache)]
    libraries = "core,os,access,global,alloc,heap,std"
    for name in libraries.split(","):
        args.extend(["--contracts", cache / "library" / name / f"{name}.contracts"])
    interfaces = []
    for name in ("core", "std"):
        folder = cache / "library" / name
        interfaces.extend(["--interface", folder / f"{name}.rti", "--codegen-interface", folder / f"{name}.rtc"])
    program = tmp / "lib.rt"
    contracts, theorem, typing = (tmp / f"positions.{ext}" for ext in ("contracts", "theorem", "typing"))
    make_contracts = [tool, "contracts", "--library-crates", libraries, *args, *interfaces,
                      "--antt", f"Lib.antt={HERE}/Spec.antt", "--output", contracts, program]
    prove = [tool, "theorem", *args, *interfaces, "--contracts", contracts,
             "--antt", f"Lib.antt={HERE}/Proof.antt", "--output", theorem, program]
    program.write_text(code)
    subprocess.run(make_contracts, check=True)
    subprocess.run(prove, check=True)
    subprocess.run([tool, "typing", *args, "--output", typing, theorem], check=True)
    program.write_text(code.replace("w << 16", "w << 15"))
    subprocess.run(make_contracts, check=True)
    result = subprocess.run(prove, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expected = ("Proof.antt", "next ≡ step kept x.now", "kept * 32768", "kept * 65536")
    if result.returncode != 1 or not all(part in result.stdout for part in expected):
        raise SystemExit(f"Expected the 15-bit shift to fail the fold step proof.\n{result.stdout}")
