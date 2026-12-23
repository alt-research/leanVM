# From the program words to the five-word header

The [hosted caller](../../../formal/Bridge/rustc_vm/vm/src/program.rs) starts its output with four digest words, in order, then the number of bytecode words. These checks connect its request to the [Lean model](../../../formal/Bridge/NativeVm/Model/Program/Prepare.lean) and verify the placement of the returned words. The body can follow the header without changing it.

For a program of `n` words, the hash request has `n + 2` backing words. The message consists of the nine ASCII bytes of `leanvm-v1` followed by eight little-endian bytes for each word. Exactly `9 + 8n` bytes enter the hash. Seven extra zero bytes in the last backing word allow a whole-word read. They do not increase the message length.

| Bytecode words | Message bytes | Full 136-byte blocks | Bytes in the tail | Lanes receiving the padding masks |
| --- | --- | --- | --- | --- |
| 0 | 9 | 0 | 9 | 1 and 16 |
| 15 | 129 | 0 | 129 | Both in 16 |
| 16 | 137 | 1 | 1 | 0 and 16 |

## What the proofs establish

1. [The caller check](caller/header.rt.in) uses the Rust dialect and the pinned [word contract](https://github.com/alt-research/leanVM/blob/f6cefef5b47a5d45096b09cc3ec0fa208ef08fef/scripts/rattle/specs/Lib.antt). On x86-64, `9 + 8n < 2^64` is equivalent to `n ≤ 2^61 - 2`. This is an arithmetic bound. The proof assumes a valid input slice. It checks both lengths, the callback's precondition, termination, panic exclusion and result at every requested index.
2. [The framing checks](padding/blocks.rt.in) extract the two rate loops, the zero guard, both padding updates and digest selection from [keccak256_words](../../../formal/Bridge/rustc_vm/vm/src/keccak.rs). They start with arbitrary states. For each full block and the final block, [AnTT](padding/Proof.antt) proves the 17 rate lanes receive the corresponding words, using zero beyond the buffer. The two padding masks are `0x100` in lane `(n + 1) % 17` and `0x8000000000000000` in lane 16. The second update uses the result of the first.
3. [Bytes.lean](Bytes.lean) derives the entire buffer, including the seven zeros, from the indexed word equation. This extends the prefix identified by the [existing IV theorem](../../../formal/Proofs/lean_vm_asm/NativeVm/Equiv/Verify.lean). [Padding.lean](Padding.lean) relates full and final lanes to the official [byte-level padding](../../../formal/Spec/Keccak.lean).
4. In [Header.lean](Header.lean), `digestWords_eq` proves that the word recurrence and the official byte model give the same digest for any shared state function. `prepared_header` applies the digest and caller contracts to the official header. It proves the exact five words and preserves an arbitrary appended body. The file also instantiates every premise with the model callback and word recurrence.

## Assumptions and tests

The caller proof replaces the hash call with a checked request and an arbitrary four-word response. It preserves the three request arguments. The framing proofs check individual parts of the hash routine with a supplied word slice. [verify.py](verify.py) checks the source markers and reverses the caller adaptations. The correspondence between the Rattle and Lean representations requires manual review.

The explicit `hash` premise of `prepared_header` requires the returned digest to agree with `digestWords keccakF1600`. Applying it to hosted Rust requires the zero initial state, the stated sequence of full blocks and one final block, the same indexed words, unchanged capacity lanes 17 through 24 during each rate update, and a native permutation matching the model. The iterator contracts expose the 17 rate lanes only. The checks leave the native permutation, allocation failures, the compiled binary and composition with the body outside the proof.

[cases.rs](cases.rs) calls the real hosted `prepare` and compares the header against RustCrypto's byte-oriented `Keccak256`. The inputs cover all reachable tail offsets, high bits, lengths around a rate boundary and a second program block. A separate [trace test](keccak.rs) copies the pinned caller prefix and word reader into a temporary crate. It records all 25 lanes before each permutation and returns distinct nonzero words. This tests call order and capacity preservation on examples. The proof runner also requires eleven specific failures after edits to lengths, bounds, indices, padding and output order.

## Reproduce

Use x86-64 Linux, Python 3.11 or newer, Rust nightly-2026-08-15 and the [pinned Lean version](../../../formal/Bridge/lean-toolchain). Put Lean on the path or set `LEAN_BIN` to its executable. Bootstrap a trusted [Rattle checkout](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) and set `RATTLE` to its root.

The runner checks the hashes of three prerequisite files from the [word proof](https://github.com/alt-research/leanVM/tree/f6cefef5b47a5d45096b09cc3ec0fa208ef08fef/scripts/rattle). It reads missing files from the local Git object database. In a checkout without that commit, fetch it first.

```bash
git fetch --no-tags https://github.com/alt-research/leanVM.git f6cefef5b47a5d45096b09cc3ec0fa208ef08fef
```

Run from the leanVM repository root. The Cargo fetch populates the registry cache for the offline test crate.

```bash
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
cargo fetch --locked
(cd "$RATTLE/rattle" && bazel build //:bootstrapped //library/std //bazel:checked_linux_logic)
python3 -B scripts/rattle/header/check.py --rattle "$RATTLE"
```

For prebuilt Bazel outputs add `--cache PATH` pointing at the directory containing `rattle`, `bazel/` and `library/`. The runner checks the checkout revision and compiler bytes and trusts the supplied logic and libraries. It builds the Lean modules, Rattle checks and Rust tests in temporary directories.
