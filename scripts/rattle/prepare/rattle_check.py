"""Recheck the component contracts, compose their interfaces and link the driver."""

import re
import subprocess

from extract import HERE, sources

REVISION = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
LIBS = "core,os,access,global,alloc,heap,std"
COMPONENTS = ("native_vm", "members", "encoding")


def logic(root, cache, prefix=""):
    # The proof and the Linux verdict use different ordered manifests.
    manifest = cache / f"bazel/{prefix}logic.hashes"
    paths = dict(std="antt/lib", native="antt/lib/native", text="antt/lib/native-text",
                 reals="antt/lib/reals", collections="antt/port/collections", seplogic="antt/port/seplogic")
    for folder, name in re.findall(r'"//(logic/[^"]+)": "([^"]+)"', (root / "bazel/BUILD.bazel").read_text()):
        paths[name] = folder
    paths["RattleCallTable"] = "build/call-table"
    yield from ["--logic-hashes", manifest, "--checked-logic", cache / f"bazel/checked_{prefix}logic"]
    for line in manifest.read_text().splitlines():
        name = line.split()[0]
        yield from ["--logic", f"{name}={root / paths[name] / 'src'}"]


def modules(files):
    return [arg for name, path in files.items() for arg in ("--antt", f"{name}.antt={path}")]


def mutations(code):
    emit = "        encoding::emit(&mut out, groups);"
    for name, old, new, expected in [
        ("header", "header(bytecode, digest)", "header(bytecode, [0; 4])",
         ("Proof.antt", "replicate {A = ℕ} 4 0", "it.args.digest ++ length")),
        ("width", "1 << BLOCK_LOG", "1 << (BLOCK_LOG - 1)",
         ("Proof.antt", "it.chunks.result.size ≡ 8192", "4096")),
        ("whole-input", "grouped(block)", "grouped(bytecode)",
         ("Proof.antt", "Result it.in-Some.field-0.now", "it.args.bytecode it.grouped-groups.result")),
        ("duplicate", emit, emit + "\n        encoding::emit(&mut out, members::grouped(block));",
         ("Proof.antt", "it.borrow-emit-2.new", "it.borrow-emit.new")),
        ("short-tail", "        let groups", "        if block.len() < 8192 { return out; }\n        let groups",
         ("goal returns-then-len-lt8192", "specs.History", "result = loop-block.out")),
        ("trailing", "    out\n", "    out.push(0);\n    out\n",
         ("goal returns,", "specs.History", "result = borrow-push.new")),
    ]:
        if code.count(old) != 1:
            raise SystemExit(f"Expected one mutation site for {name}")
        yield name, code.replace(old, new), expected


def verify(root, cache, tmp, deps):
    tool = root / "build/rattle"
    if subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip() != REVISION:
        raise SystemExit(f"Expected Rattle {REVISION}")
    subprocess.run(["cmp", cache / "rattle", tool], check=True)
    driver = tmp / "driver"
    header, padding, grouped, writer, outer = sources(deps, driver)
    common = ["--threads", "4", *logic(root, cache)]
    libraries = []
    for name in LIBS.split(","):
        common.extend(["--contracts", cache / "library" / name / f"{name}.contracts"])
        libraries.append(cache / "library" / name / f"{name}.theorem")

    def interfaces(names):
        for name in ("core", "std", *names):
            folder = (cache / "library" if name in ("core", "std") else tmp) / name
            yield from ["--interface", folder / f"{name}.rti", "--codegen-interface", folder / f"{name}.rtc"]

    def imports(names):
        for name in names:
            yield from ["--contracts", tmp / name / f"{name}.contracts"]

    def build(name, code, specs, proofs, uses=(), control=None):
        folder = tmp / (control[0] if control else name)
        folder.mkdir()
        src = folder / "lib.rt"
        src.write_text(code)
        contracts, theorem, typing = [folder / f"{name}.{ext}" for ext in ("contracts", "theorem", "typing")]
        args = ["--crate-name", name, *common, *imports(uses), *interfaces(uses)]
        subprocess.run([tool, "contracts", "--library-crates", LIBS, *args, *modules(specs),
                        "--output", contracts, src], check=True)
        prove = [tool, "theorem", *args, "--contracts", contracts, *modules(proofs), "--output", theorem, src]
        if control:
            label, expected = control
            result = subprocess.run(prove, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode != 1 or not all(fragment in result.stdout for fragment in expected):
                raise SystemExit(f"Expected the {label} mutation to fail at its composition goal.\n{result.stdout}")
            print(f"Rejected the {label} mutation.")
            return
        subprocess.run(prove, check=True)
        subprocess.run([tool, "typing", "--crate-name", name, *common, *imports(uses),
                        "--output", typing, theorem], check=True)
        if name != "padding":
            subprocess.run([tool, "interface", "--crate-name", name, *interfaces(uses), "--output", folder / f"{name}.rti",
                            "--codegen-output", folder / f"{name}.rtc", src], check=True)
        print(f"Checked {name}.")

    build("native_vm", header, {"Lib": deps / "specs/Lib.antt"}, {"Lib": deps / "proofs/Lib.antt"})
    p = deps / "header/padding"
    build("padding", padding, {"Lib": p / "Spec.antt"}, {"Lib": p / "Proof.antt", "Invariants": p / "Invariants.antt"})
    m = deps / "members/map"
    build("members", grouped, {"Lib": m / "Spec.antt"},
          {"Lib": m / "Proof.antt", "Membership": m / "Membership.antt", "Invariants": m / "Invariants.antt"})
    e = deps / "encoding"
    build("encoding", writer, {"Lib": e / "Spec.antt", "Order": e / "map/Order.antt"},
          {"Lib": e / "Proof.antt", "Initial": e / "map/Initial.antt", "Invariants": e / "Invariants.antt"})
    specs = {"Lib": HERE / "Spec.antt"}
    proofs = {"Lib": HERE / "Proof.antt", "Invariants": HERE / "Invariants.antt"}
    build("prepared", outer, specs, proofs, COMPONENTS)

    linked = (*COMPONENTS, "prepared")
    main = driver / "show.theorem"
    subprocess.run([tool, "theorem", "--crate-name", "show", *common, *imports(linked), *interfaces(linked),
                    *modules({"Lib": HERE / "Driver.antt"}), "--output", main, driver / "main.rs"], check=True)
    exe = driver / "show.verdict"
    subprocess.run([tool, "verdict", "--crate-name", "show", "--threads", "4", *logic(root, cache, "linux_"),
                    "--output", exe, *libraries, *(tmp / n / f"{n}.typing" for n in linked), main], check=True)
    for label, changed, expected in mutations(outer):
        build("prepared", changed, specs, proofs, COMPONENTS, (label, expected))
    return exe
