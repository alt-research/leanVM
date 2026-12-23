# Nonzero positions in a prepared program block

The [hosted Rust caller](../../../formal/Bridge/rustc_vm/vm/src/program.rs) groups the nonzero words of each block before it sorts or packs the groups. For the block `[7, 0, 7, 5]`, key 7 has positions `[0, 2]`, key 5 has `[3]`, and no group has key 0. The index advances even when the filter skips a zero. The next block starts again at index 0.

For every key `q` and position `j`, both proofs establish this equation, treating an absent group as an empty list.

```text
count(j, group(q)) = 1   if j is in range and block[j] = q and q != 0
                     0   otherwise
```

## What each check establishes

- [BlockMembers.lean](BlockMembers.lean) imports the [official definition](../../../formal/Bridge/NativeVm/Model/Program/Prepare.lean). The five `Rattle.blockMembers_*` theorems cover distinct keys, nonempty groups with strictly increasing positions in range, the exact lookup, the count equation and the effect of appending one word. They apply to arbitrary lists. The file checks the axiom lists.
- [check.py](check.py) pins the Rust and Lean source files. It copies the map constructor and the complete grouping loop from `prepare` into a function that takes one slice and returns the map. It adds a totality annotation and a [contract](map/Spec.antt). [The loop invariant](map/Invariants.antt) states that finishing the unread suffix gives the same lookup as scanning the whole block. [Proof.antt](map/Proof.antt) checks skipped words, entry creation, appending to an existing group, termination and trailing zeros. The result includes map validity.
- [Membership.antt](map/Membership.antt) derives `lookup_indices` and `exact_count` from that postcondition. The independent list of matching indices uses neither a tree nor an accumulator. An out-of-range read defaults to zero, which cannot match a nonzero key.
- [cases.rs](cases.rs) calls the hosted Rust `prepare` and reconstructs the input from its serialized groups independently of group order. Tests cover every block of length 0 through 7 over three values, full blocks with zero, one or 8,192 groups, and a high-bit key spanning a full and a partial block. A swapped-position example must fail reconstruction.

The Rattle proof uses the default dialect and its `BTreeMap` and `Vec` contracts. The Rust dialect's [raw entry implementation](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/third_party/rust/std/src/collections/btree_map/raw_entry.rt) marks `or_default` partial. The loop text is unchanged. Matching the two proof languages and relating the library models to the native build still require review. The outer chunk iterator, ordering between groups, serialization and the compiled binary remain outside the theorem.

## Reproduce

Use x86-64 Linux, Python 3, Rust nightly-2026-08-15 and the [pinned Lean version](../../../formal/Bridge/lean-toolchain). Put Lean on the path or set `LEAN_BIN` to its executable. Set `RATTLE` to a trusted checkout of [Rattle at 3237c1496](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). Bootstrap its compiler and call table. Run from the leanVM repository root.

```bash
(cd "$RATTLE/rattle" && bazel build //:bootstrapped //library/std //bazel:checked_linux_logic)
RUSTUP_TOOLCHAIN=nightly-2026-08-15 python3 -B scripts/rattle/members/check.py --rattle "$RATTLE"
```

For prebuilt Bazel outputs add `--cache PATH` pointing at the directory containing `rattle`, `bazel/` and `library/`. The runner checks the Rattle revision and compiler bytes. It trusts the supplied logic and library artifacts. It builds the hosted crate offline. All generated files use a temporary directory.

The runner requires three separate proof failures. The controls reverse the zero filter, push zero instead of the actual index, and claim that a matching index occurs twice. Each failure must identify the intended proof goal.
