"""Exercise the report on the selected Rust files in a temporary Git repository."""

import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from source_report import BASE, REGIONS, ROOT, TREE, affected, git, report

EXECUTOR = "crates/prover/lean_vm_core/src/cpu/execute.rs"
FIELD = "crates/prover/primitives/src/field/gf2_64x3.rs"


class SourceReport(unittest.TestCase):
    def setUp(self):
        # Git hooks can export the invoking repository's index and worktree.
        clean = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env = patch.dict(os.environ, clean, clear=True)
        env.start()
        self.addCleanup(env.stop)
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        git(self.root, "init", "-q", "--template=")
        for path in REGIONS:
            out = self.root / path
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(git(ROOT, "show", f"{BASE}:{path}"))
        (self.root / "crates/other.rs").write_text("// other\n")
        self.commit()
        self.base = git(self.root, "rev-parse", "HEAD").strip()
        self.tree = git(self.root, "rev-parse", "HEAD:crates").strip()

    def commit(self):
        git(self.root, "add", "crates")
        git(self.root, "-c", "user.name=Test", "-c", "user.email=test@example.org",
            "-c", "core.hooksPath=/dev/null", "commit", "--no-gpg-sign", "-qm", "Fixture")

    def findings(self):
        return "\n".join(report(self.root, self.base, self.tree, REGIONS))

    def test_ranges_and_pin(self):
        self.assertEqual(git(ROOT, "rev-parse", f"{BASE}:crates").strip(), TREE)
        for path, regions in REGIONS.items():
            lines = (self.root / path).read_text().splitlines()
            previous = 0
            for first, last, *_ in regions:
                self.assertTrue(previous < first <= last <= len(lines), (path, first, last))
                previous = last
        self.assertEqual(self.findings(), "")
        with self.assertRaisesRegex(SystemExit, "pins disagree"):
            list(report(self.root, self.base, TREE, REGIONS))

    def test_selected_regions(self):
        # Replace one line per region and check every reported consumer by name.
        for path, regions in REGIONS.items():
            file = self.root / path
            original = file.read_text()
            for first, last, name, _ in regions:
                with self.subTest(path=path, name=name):
                    lines = original.splitlines(keepends=True)
                    lines[first - 1] = "// changed\n"
                    file.write_text("".join(lines))
                    self.assertIn(f"{path}:{first}-{last}  {name}", self.findings())
            file.write_text(original)

    def test_committed_insertion_and_local_deletion(self):
        path = self.root / EXECUTOR
        text = path.read_text()
        self.assertIn("let vc = if is_xor", text)
        path.write_text(text.replace("let vc = if is_xor", "// inserted\nlet vc = if is_xor"))
        self.commit()
        (self.root / FIELD).unlink()
        result = self.findings()
        self.assertIn("HEAD differs", result)
        self.assertIn("xor_dispatch, mul_dispatch", result)
        self.assertIn("karatsuba (MUL_NATIVE)", result)

    def test_outside_selection(self):
        (self.root / "crates/other.rs").write_text("// changed\n")
        path = self.root / EXECUTOR
        path.write_text("// unrelated\n" + path.read_text())
        result = self.findings()
        self.assertIn("outside the mapped files", result)
        self.assertIn("outside the mapped regions", result)
        self.assertNotIn("SET_CONSTANT", result)

    def test_staged_change_hidden_by_working_copy(self):
        path = self.root / EXECUTOR
        original = path.read_text()
        path.write_text(original.replace("set.push(Srow {", "set.push(BadRow {"))
        git(self.root, "add", EXECUTOR)
        path.write_text(original)
        result = self.findings()
        self.assertIn("Staged files", result)
        self.assertIn("dispatch (SET_CONSTANT)", result)

    def test_boundaries(self):
        regions = [(10, 11), (12, 12)]
        self.assertEqual(affected("@@ -11,0 +12 @@", regions), regions)
        self.assertEqual(affected("@@ -12 +11,0 @@", regions), [regions[1]])
        self.assertEqual(affected("Binary files differ", regions), regions)


if __name__ == "__main__":
    unittest.main()
