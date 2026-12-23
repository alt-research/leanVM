# Review the Rust source used by the leanISA proofs

The [three-instruction extractor](https://github.com/alt-research/leanVM/blob/8c9badf5967e6c38741d97f005df6e9ddb16610b/scripts/leanisa/extract.py) specializes a shared dispatch arm and adapts the arithmetic to Rattle. A change in that arm can affect both XOR and MUL_NATIVE. A change in the missing-factor helper affects the MUL_NATIVE proof. Use this report to locate the affected code before changing the tree pin.

From the repository root, with Git and Python 3, run

```bash
python3 -B scripts/leanisa/source_report.py --list
python3 -B scripts/leanisa/test_source_report.py -v
```

The checkout needs [the baseline commit](https://github.com/alt-research/leanVM/tree/652b0d5b70044988073c5ebb1ae542adae741809) in its Git history. The report works independently of the extractor. Omit `--list` to show only changes.

1. Check that the pinned commit contains the expected `crates/` tree. The report reads Git without changing the pins or the checkout.
2. Review each changed snapshot. The report checks the commit, staging area and tracked working files. Each range in [regions.py](regions.py) uses the baseline file and inclusive line numbers. An insertion can touch either adjacent region. A binary or mode-only change in a mapped file flags the whole file.
3. Review the named consumers and transformations, including the caller and any omitted branches. A change outside a mapped region may still affect the proof. Any tracked change under `crates/` gives a nonzero exit. Untracked files and paths outside `crates/` are outside the check.
4. If the source changes, review the extraction, update the regions and pins together, and repeat the proofs and negative controls. The tool never updates them automatically.

The ranges describe direct source dependencies in the pinned revision. They cannot identify every semantic dependency. A clean report establishes source agreement in the checked tree. It leaves the source-to-model correspondence for review.
