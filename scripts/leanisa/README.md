# SET_CONSTANT, one serial instruction

The [leanISA specification](../../doc/leanvm/body/02-vm-specification.tex) fixes the memory witness for the entire execution. A SET at the frame-relative address `a = fp + o` requires that the word there equal the three immediate limbs. The [Rust executor](../../crates/prover/lean_vm_core/src/cpu/execute.rs) constructs a partial assignment as it runs. These checks connect a single dispatched SET to that fixed-memory equation using Rattle and AnTT. The proof has no dependency on the upstream Lean definitions, theorems or test vectors.

## Result

Let `M` and `M'` be the assigned words before and after dispatch. Let `W` be any fixed image observed at indices below `n`. Agreement means that each assigned cell in that prefix has the same value in the image. Under the entry conditions below, [set-correct](proofs/Refinement.antt) proves

```text
success with (pc + 1, fp, steps + 1) and a < n and W agrees with M'
    iff
a < 2^28 and a < n and W agrees with M and W[a] = (k0, k1, k2).
```

The Rust address bound and the extent of a particular witness are separate. The theorem quantifies over every prefix length and uses triples of natural numbers for words. Rattle bounds the executing limbs to u64. A concrete ISA witness additionally has the required memory size, bounded limbs, public inputs and constraints from the other instructions.

* [The dispatch contract](specs/Lib.antt) specifies all three outcomes. Out-of-range addresses fail before the store. A different value in a written cell causes a conflict. Fresh and identical writes succeed, including writes of zero. The bytecode visit count increments before the address check. Only success increments the cell count, updates its maximum and appends a SET row with the old PC, frame pointer and both old counts. The projection preserves the old rows and memory on error. The outer interpreter's error path has its own state handling.
* [Witness.antt](proofs/Witness.antt) defines agreement independently of the Rust types. It proves preservation of assigned words, existence of a completion, both directions of the witness equation, and exclusion of conflicting assignments.
* [Refinement.antt](proofs/Refinement.antt) takes the exact `Step` postcondition of the checked code to that relation. `accepts-iff` characterizes success. `set-correct` also relates success to a particular fixed image. `fresh-set` covers sufficient zero extension of logical memory. `counter-room` derives space for an increment given the step limit and an access budget for the preceding execution.
* [Address.antt](proofs/Address.antt) derives the frame-relative and sequential PC laws for powers of the generator, given associativity and a right identity. It leaves the concrete field implementation and the address decoder outside the proof.

## Connection to Rust

[extract.py](extract.py) checks the Git tree of `crates/` against [652b0d5b7](https://github.com/leanEthereum/leanVM/tree/652b0d5b70044988073c5ebb1ae542adae741809) and requires a clean tracked source tree. It inserts the original `run_at`, `cell_at`, `store`, `put`, `bump`, `put_counted`, `from_scalar` and `F192::new` bodies, the fetch counter update, the `Op::Set` arm and the step increment into [step.rt.in](step.rt.in). Run `python3 scripts/leanisa/extract.py` to inspect the resulting code.

The contract starts after the caller selects a serial SET for execution. PC is in a visit array of at most 2^30 entries, the visit count is at most the prior step count, and the latter is below 2^27. For an address below 2^28 the projected memory covers the target, its state is unlinked, and its count can be incremented. The physical page and slot formulas index a flat vector. Fresh cells may be represented by a zero extension. The proof checks arithmetic, indices and the unreachability of a panicking replacement for linked propagation. The projected error keeps the fault kind and omits diagnostics.

The abstraction of machine storage, partial assignments, field limbs and trace rows is a manual correspondence. The proof assumes normal allocation. It does not verify page allocation, pointer operations, linked writes, hints, segments, fetch and halt decisions, or global execution invariants. The standalone verdict concerns the [checked example](main.rt) under [Rattle's trust assumptions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md). The ordinary rustc executor is covered separately by tests.

## Reproduce

Use x86-64 Linux, Python 3 and a trusted checkout of [Rattle](https://github.com/anthropics/rattle) at `3237c1496bb7566637d2bacf51c67d8c984d4e56`. Set `RATTLE` to its checkout root. Bootstrap the compiler and call table following its build instructions. Populate its standard library and logic outputs once.

```bash
(cd "$RATTLE/rattle" && bazel build //:bootstrapped //library/std //bazel:checked_linux_logic)
```

From the leanVM root, run the contracts, theorems, typing, executable verdict, example and negative controls.

```bash
python3 -B scripts/leanisa/check.py --rattle "$RATTLE"
```

For a prebuilt cache add `--cache PATH` pointing to the trusted Bazel output directory with `rattle`, `library/` and `bazel/`. The script checks the compiler bytes. Each run uses fresh output directories. The controls change the address bound, duplicate-write rule, counter, limb order, frame offset, PC increment and trace field individually. Another control reverses two limbs in the conclusion of the witness theorem. Each must fail the intended proof.

Add `--rust` for the [official executor tests](official.rs) or run them separately. They use a temporary copy with a test-only module appended to reach private trace and address helpers. Production code stays unchanged. The runner defaults to Rust `nightly-2026-08-15` and uses locked offline dependencies.

```bash
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
cargo fetch --locked
python3 -B scripts/leanisa/check_rust.py
```
