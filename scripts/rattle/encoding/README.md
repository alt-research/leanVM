# Canonical encoding of prepared program blocks

The [hosted caller](../../../formal/Bridge/rustc_vm/vm/src/program.rs) orders the groups of each block by increasing position count. If two counts are equal, the smaller unsigned word comes first. The stream starts with the group count. Each group contains the word, its position count and four positions per packed word, starting in the low 16 bits. Unused lanes are zero.

For input `[9, 7, 9, 5]` the groups are `5 → [3]`, `7 → [1]` and `9 → [0, 2]`. The last group starts at position zero. The count distinguishes that position from padding.

```text
group count     word count positions     word count positions     word count positions
          3        5     1         3        7     1         1        9     2 0x0002_0000
```

## Proofs

[check.py](check.py) extracts two contiguous parts of the pinned `prepare` source and the `PACKED` constant. The wrappers take an existing output vector. Both use the [same word equations](Spec.antt) and [loop invariant](Invariants.antt). The invariant says that appending the rows still to write would finish the stream, with the original prefix intact.

| Check | Input and conclusion |
| --- | --- |
| [Map to stream](map/Initial.antt) | In Rattle's default dialect, start with a valid map. Collecting entries gives key order. The stable count sort preserves that order within ties. The output appends the count and all rows of a [canonical permutation](map/Order.antt) of the original entries. Permuting whole entries preserves the order of positions inside each entry. |
| [Vector to stream](vector/Initial.antt) | The Rust dialect checks the writer independently on any vector, in its [given order](vector/Order.antt). This check starts after sorting. |
| [Writing each group](Proof.antt) | In both runs the count comes from the full list, each iterator advances to exhaustion, and the reverse fold gives the right fold of each chunk of at most four positions. |
| [Order.lean](Order.lean) | The official [blockMembers](../../../formal/Bridge/NativeVm/Model/Program/Prepare.lean) has the specified order. Only one permutation satisfies both ordering rules. |
| [Decode.lean](Decode.lean) | Counts fit in 64 bits. A reader that checks zero padding recovers the groups and leaves an arbitrary suffix unchanged. Given the bytecode length, it consumes the whole prepared body after the five header words, including a partial final block. |
| [Encoding.lean](Encoding.lean) | `Rattle.canonical_stream` starts with distinct input keys and the per-key lookup equation. Under the permutation, order and row equations, the words equal the official `blockWords` and the reader stops exactly before the suffix. A concrete tie exercises all the premises. |

The default dialect supplies the map iteration and stable sorting contracts needed here. The Rust dialect checks only the writer. Matching the AnTT and Lean representations still requires manual review. The proof relies on the library models and the [Rattle trust assumptions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md). It leaves the native binary, allocation failures, header computation and composition of the full Rust caller open. The Lean reader specifies exact consumption of generated words. It makes no claim that the production verifier rejects every noncanonical stream.

## Reproduce

Use x86-64 Linux, Python 3, Rust nightly-2026-08-15 and the [pinned Lean version](../../../formal/Bridge/lean-toolchain). Put Lean on the path or set `LEAN_BIN` to its executable. Set `RATTLE` to a trusted [Rattle checkout](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) and bootstrap its compiler and call table.

The reader reuses the [lane theorem](https://github.com/alt-research/leanVM/blob/794d6858c1343d985ce4af1edd7c36a1037f2d58/scripts/rattle/positions/PackPositions.lean) and [group membership lemmas](https://github.com/alt-research/leanVM/blob/274fd511392de7fadaa166cf60e460e83ebf0be9/scripts/rattle/members/BlockMembers.lean). The runner checks their file hashes and reads missing files from the pinned commits in the local Git object database. In a checkout without those objects, fetch them first. This leaves the current branch unchanged.

```bash
git fetch --no-tags https://github.com/alt-research/leanVM.git \
  794d6858c1343d985ce4af1edd7c36a1037f2d58 \
  274fd511392de7fadaa166cf60e460e83ebf0be9
```

Run from the leanVM repository root.

```bash
(cd "$RATTLE/rattle" && bazel build //:bootstrapped //library/std //bazel:checked_linux_logic)
RUSTUP_TOOLCHAIN=nightly-2026-08-15 python3 -B scripts/rattle/encoding/check.py --rattle "$RATTLE"
```

For prebuilt Bazel outputs add `--cache PATH` pointing at the directory containing `rattle`, `bazel/` and `library/`. The runner checks the compiler bytes and checkout revision, trusts the supplied libraries and logic, and builds the hosted crate offline. It uses temporary directories for generated files.

The runner requires the proof checker to reject a changed sort key, reversed tie rule, wrong group count, wrong position count and nonzero fold seed. [Rust tests](cases.rs) compare the hosted output after the header with an independent encoder that sorts value and position pairs and writes each lane directly. They also exercise hand-packed examples, block boundaries, and six malformed streams against the comparison routine.
