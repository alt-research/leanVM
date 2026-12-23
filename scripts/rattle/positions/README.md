# Packed positions in the prepared program

The [hosted Rust caller](../../../formal/Bridge/rustc_vm/vm/src/program.rs) packs up to four positions in a 64-bit word. Position zero is valid. For example, `[0, 1, 8191]` gives `0x0000_1fff_0001_0000`. The low zero denotes the first position. The high zero is padding. The caller keeps the count separately.

## What the checks establish

- [PackPositions.lean](PackPositions.lean) imports the [official model](../../../formal/Bridge/NativeVm/Model/Program/Prepare.lean). For block-relative positions below 8192, `Rattle.packPositions_word` proves the right-fold equation. `Rattle.packPositions_lane` proves that lane `i` for `0 ≤ i < 4` contains position `i` or zero when absent. This includes the empty list. The result only describes the first four lanes even for longer lists.
- [verify.py](verify.py) takes the complete expression `four.iter().rev().fold(0, |w, &p| (w << 16) | p)` from the pinned Rust source and wraps it in a function over an arbitrary slice of `u64`. Rattle checks totality and the [word contract](Spec.antt). [Proof.antt](Proof.antt) relates the reversed iterator fold to a right fold. A negative control changes the shift from 16 to 15 and requires that specific fold step to fail.
- [cases.rs](cases.rs) runs the hosted `prepare` function on eight examples. Hand-packed expectations cover empty input, a zero block, one through five positions, and a second block starting at position zero.

Both folds start at zero. Each step takes the bitwise OR of the position with `(w * 2^16) % 2^64`. The correspondence between Lean and AnTT and the extraction of the expression require manual review. The caller still has to provide the right chunks, bounds, order and counts. The tests exercise this caller on examples. The proofs leave the compiled binary outside their scope.

## Reproduce

Use x86-64 Linux, Python 3, Rust nightly-2026-08-15 and the [pinned Lean version](../../../formal/Bridge/lean-toolchain). Put Lean on the path or set `LEAN_BIN` to its executable. Set `RATTLE` to a trusted checkout of [Rattle at 3237c1496](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Bootstrap its compiler and call table. In the leanVM repository root, run

```bash
(cd "$RATTLE/rattle" && bazel build //:bootstrapped //library/std //bazel:checked_linux_logic)
RUSTUP_TOOLCHAIN=nightly-2026-08-15 python3 -B scripts/rattle/positions/check.py --rattle "$RATTLE"
```

For prebuilt Bazel outputs, add `--cache PATH` pointing at the directory containing `rattle`, `bazel/` and `library/`. The runner checks the Rattle revision and compares the compiler bytes. It trusts the supplied library and logic artifacts. It builds the hosted Rust crate offline and puts generated files in a temporary directory.
