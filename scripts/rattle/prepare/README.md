# Complete prepared program stream

The [hosted caller](../../../formal/Bridge/rustc_vm/vm/src/program.rs) writes four digest words and the bytecode length, then processes consecutive blocks of 8,192 input words. The last block may be short. Empty input gives just the five header words. A nonempty block containing only zeros still contributes its group count of zero.

## What the proof connects

[Spec.antt](Spec.antt) records the unread input and the accumulated words as the two indices of `History`. There are two constructors.

1. Start with the complete input and the header returned by the checked caller.
2. With some input left, group its first 8,192 words or the shorter final slice. Write precisely those groups after the existing output and continue with the remaining input.

[The outer loop](prepare.rt.in) uses the Rust dialect. [Its proof](Proof.antt) uses the slice iterator's `Cuts` contract to identify the borrowed block and the unread suffix. The [invariant](Invariants.antt) fixes the width and keeps the history. The number of unread input words decreases. The postcondition requires an empty remainder.

[Composition.lean](Composition.lean) proves that appending the official encoding of the unread suffix to the current output gives [`NativeVm.Model.prepare`](../../../formal/Bridge/NativeVm/Model/Program/Prepare.lean) of the original input. At exhaustion, `Rattle.Composition.prepare_eq` gives equality of the entire list, including its length. The model reader returns every group and no trailing words. A checked example constructs the hypotheses for `[5, 7, 5, 9]`, where the repeated 5 moves behind 7 and 9.

| Checked interface | Interpretation in Lean |
| --- | --- |
| [Indexed input words](https://github.com/alt-research/leanVM/pull/6) and [Header](https://github.com/alt-research/leanVM/pull/20) | A digest is four words. The header equation maps each word to its natural number. `prepared_header` identifies the digest and count under the word callback and hash premises. |
| [Group membership](https://github.com/alt-research/leanVM/pull/15) | A valid map has strictly increasing unsigned keys. `Grouped` uses the `lookup_indices` consequence of the scan contract. Lean proves that these recursive indices give the official filtered positions, with no entry for zero or a missing key. |
| [Position packing](https://github.com/alt-research/leanVM/pull/8) and [Block encoding](https://github.com/alt-research/leanVM/pull/18) | `Encoded` preserves whole groups by permutation, compares counts and unsigned keys, and appends the count and rows. Lean turns the pairwise order and the output equation into an exact block using `canonical_stream`. |

The Lean and AnTT proofs run separately. The correspondence of their representations and of the two history constructors requires review. In particular, the Lean relation uses `UInt64` for word values and natural numbers for positions. The AnTT contracts use natural numbers for both, with word bounds coming from Rattle's types. The map and sort use the default Rattle collection contracts. The result depends on their correspondence to the native library.

## Source and hash boundary

[extract.py](extract.py) checks the source and [prerequisite hashes](inputs.txt) before loading the earlier extractors. It replaces the header, grouping and emission regions by calls to their checked functions. It copies the loop line, block constant and final return. Expanding the calls must recover the executable statements of `prepare` byte for byte. The wrappers supply imports, signatures and contracts. [rattle_check.py](rattle_check.py) recompiles and checks each component and uses its generated interface and contracts to check the traversal.

The traversal takes the four-word digest as a parameter. The linked [driver](driver.rs.in) computes that argument with the pinned hosted word reader and permutation. The separate padding checks cover the 17 rate lanes. The functional theorem still assumes the header digest contract, including zero initialization, block sequencing, unchanged capacity lanes during absorption and agreement of the native permutation with the model. Linking and running the driver exercises that boundary. It does not discharge the hash premise. The proofs also leave the compiled native binary, allocation failures, guest validation and caching outside scope.

## Reproduce

Use x86-64 Linux, Python 3.11 or newer, Rust nightly-2026-08-15, the [pinned Lean version](../../../formal/Bridge/lean-toolchain) and a trusted [Rattle checkout](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Set `RATTLE` to its root, bootstrap the compiler and call table, and put Lean on the path or set `LEAN_BIN` to its executable.

Run from the leanVM repository root. If the prerequisite files are absent, the runner reads them from local Git objects. Fetch missing commits first. This leaves the current branch unchanged.

```bash
git fetch --no-tags https://github.com/alt-research/leanVM.git \
  f6cefef5b47a5d45096b09cc3ec0fa208ef08fef \
  794d6858c1343d985ce4af1edd7c36a1037f2d58 \
  274fd511392de7fadaa166cf60e460e83ebf0be9 \
  63eedcf10f086c100f85b7f4343c7c26bd6d31f4 \
  c77fdb934c03f7242e0dfc6d393880bc8c2ed7d0
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
cargo fetch --locked
(cd "$RATTLE/rattle" && bazel build //:bootstrapped //library/std //bazel:checked_linux_logic)
python3 -B scripts/rattle/prepare/check.py --rattle "$RATTLE"
```

For an existing Bazel build add `--cache PATH` pointing at the directory with `rattle`, `bazel/` and `library/`. The runner checks the Rattle revision and compiler bytes and trusts the supplied logic and libraries. It builds in a temporary directory and runs Cargo offline.

Six mutations must fail at the intended composition checks. They replace the digest, change the width, group the entire input at each step, emit twice, omit a short tail or append an extra word. The [native harness](native.rs) compares the full hosted output with the RustCrypto byte hash and independent pair-sorting encoder from the earlier tests. The runner then compares every output word with the linked Rattle executable and the official Lean model.
