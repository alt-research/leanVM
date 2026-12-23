#!/usr/bin/env python3
"""List the Rust regions used by the leanISA proofs and report changes to the pinned tree."""

import argparse
from pathlib import Path
import re
import subprocess

from regions import REGIONS

ROOT = Path(__file__).resolve().parents[2]
BASE = "652b0d5b70044988073c5ebb1ae542adae741809"
TREE = "8a73b0207aa2bc3dbaf753bc68eff7904c3ba3b0"


def git(root, *args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=root).decode(errors="surrogateescape")


def affected(diff, regions):
    """Intersect zero-context Git hunks with the original one-based, inclusive ranges."""
    hunks = re.findall(r"^@@ -(\d+)(?:,(\d+))? \+", diff, re.MULTILINE)
    if not hunks:
        # A binary replacement or a mode change has no reliable line information.
        return list(regions)
    hits = []
    for region in regions:
        first, last = region[:2]
        for start, count in hunks:
            lo = int(start)
            size = int(count or 1)
            # A pure insertion follows line lo. Include both adjacent lines.
            hi = lo + size - 1 if size else lo + 1
            if lo <= last and first <= hi:
                hits.append(region)
                break
    return hits


def describe(path, region):
    first, last, consumers, transform = region
    return f"{path}:{first}-{last}  {consumers}  {transform}"


def changes(root, base, regions, target):
    args = ("diff", "--no-renames", "--no-ext-diff", "--no-textconv", "--no-color", base, *target)
    names = git(root, *args, "--name-only", "-z", "--", "crates")
    for path in filter(None, names.split("\0")):
        if path not in regions:
            yield f"{path}  outside the mapped files"
            continue
        diff = git(root, *args, "--unified=0", "--", path)
        hits = affected(diff, regions[path])
        if not hits:
            yield f"{path}  outside the mapped regions"
        for region in hits:
            yield describe(path, region)


def report(root, base, tree, regions):
    if git(root, "rev-parse", f"{base}:crates").strip() != tree:
        raise SystemExit("The baseline and crates tree pins disagree.")
    # Always use baseline coordinates, even after a committed insertion shifted a function.
    if git(root, "diff", "--name-only", "-z", base, "HEAD", "--", "crates"):
        yield "HEAD differs from the pinned crates tree."
        yield from changes(root, base, regions, ["HEAD"])
    if git(root, "diff", "--cached", "--name-only", "-z", "HEAD", "--", "crates"):
        yield "Staged files differ from HEAD. The report uses baseline line numbers."
        yield from changes(root, base, regions, ["--cached"])
    if git(root, "diff", "--name-only", "-z", "--", "crates"):
        yield "Tracked working files have unstaged changes. The report uses baseline line numbers."
        yield from changes(root, base, regions, [])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="also show all selected baseline regions")
    args = parser.parse_args()
    if args.list:
        for path, regions in REGIONS.items():
            for region in regions:
                print(describe(path, region))
    findings = list(report(ROOT, BASE, TREE, REGIONS))
    if findings:
        print(*findings, sep="\n")
        raise SystemExit("Review the changes before updating the leanISA projection.")
    print(f"Tracked crates match {BASE}.")


if __name__ == "__main__":
    main()
