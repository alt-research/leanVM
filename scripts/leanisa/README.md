# Serial SET_CONSTANT, XOR and their composition

The [leanISA specification](../../doc/leanvm/body/02-vm-specification.tex) fixes the memory witness for the entire execution. The [Rust executor](../../crates/prover/lean_vm_core/src/cpu/execute.rs) constructs a partial assignment as it runs. Rattle checks the selected instruction bodies, and AnTT relates their postconditions to the fixed-memory equations. This proof has no dependency on upstream Lean definitions, theorems or test vectors.

## SET_CONSTANT

Let `M` and `M'` be the assigned words before and after dispatch. Let `W` be any fixed image observed at indices below `n`. Agreement means that each assigned cell in that prefix has the same value in the image. For a SET at the effective address `d = fp + o`, under the entry conditions below, [set-correct](proofs/Refinement.antt) proves

```text
success with (pc + 1, fp, steps + 1) and d < n and W agrees with M'
    iff
d < 2^28 and d < n and W agrees with M and W[d] = (k0, k1, k2).
```

The Rust address bound and the extent of a particular witness are separate. The theorem quantifies over every prefix length and uses triples of natural numbers for words. Rattle bounds the executing limbs to u64. A concrete ISA witness additionally has the required memory size, bounded limbs, public inputs and constraints from the other instructions.

* [The dispatch contract](specs/Lib.antt) specifies all three outcomes. Out-of-range addresses fail before the store. A different value in a written cell causes a conflict. Fresh and identical writes succeed, including writes of zero. The bytecode visit count increments before the address check. Only success increments the cell count, updates its maximum and appends a SET row with the old PC, frame pointer and both old counts. The projection preserves the old rows and memory on error. The outer interpreter's error path has its own state handling.
* [Witness.antt](proofs/Witness.antt) defines agreement independently of the Rust types. It proves preservation of assigned words, existence of a completion, both directions of the witness equation, and exclusion of conflicting assignments.
* [Refinement.antt](proofs/Refinement.antt) takes the exact `Step` postcondition of the checked code to that relation. `accepts-iff` characterizes success. `set-correct` also relates success to a particular fixed image. `fresh-set` covers sufficient zero extension of logical memory. `counter-room` derives space for an increment given the step limit and an access budget for the preceding execution.
* [Address.antt](proofs/Address.antt) derives the frame-relative and sequential PC laws for powers of the generator, given associativity and a right identity. It leaves the concrete field implementation and the address decoder outside the proof.

## XOR

Let `a`, `b`, `c` be the two source addresses and the destination, each the frame pointer plus its offset. The witness size must cover these addresses. When the two sources are assigned, [written-xor](proofs/Xor.antt) proves

```text
success with (pc + 1, fp, steps + 1) and W agrees with M'
    iff
all three addresses are below 2^28 and W agrees with M
and W[c] = W[a] XOR W[b].
```

[XorWitness.antt](proofs/XorWitness.antt) defines XOR on three limbs and proves the per-bit rule and self-cancellation. [Xor.antt](proofs/Xor.antt) connects the executor's two ordered reads and one write to that definition. Address failure precedes both reads. On a conflicting destination the local state retains both reads and their diagnostics. There is no destination increment or XOR row on failure.

The general theorem `xor-correct` handles fresh sources too. A fresh cell must contain zero on entry. Reading it fixes zero and appends its address to `unwritten_reads`. The witness must agree with these chosen values in addition to satisfying the XOR equation. This qualification is necessary because an equation may admit other assignments. [clean-iff](proofs/Access.antt) proves that a successful XOR leaves the log unchanged exactly when both inputs were already assigned. The [Rust prover](../../crates/prover/lean_vm_core/src/cpu/mod.rs#L210) refuses a nonempty log.

## SET followed by XOR

[set-xor-correct](proofs/Composition.antt) composes the checked postconditions using the same memory image. When each XOR source is supplied by SET or was already written, `supplied-pair` reduces the result to

```text
success with (pc + 2, fp, steps + 2) and W agrees with M'
    iff
all four addresses are below 2^28 and W agrees with M
and W[d] = (k0, k1, k2) and W[c] = W[a] XOR W[b].
```

The statements allow every address overlap. For example, SET of zero followed by XOR with all four accesses at the same initially fresh cell succeeds. The XOR row holds old counts `(1, 2, 3)`, and the final cell count is four. SET of a nonzero value at that address causes the subsequent write of zero to conflict. `pair-counts` counts each occurrence separately. `pair-clean-iff` characterizes when a successful pair adds no fresh reads, and `stops-at-set` rules out a second fetch if SET fails.

## Connection to Rust

[extract.py](extract.py) checks the Git tree of `crates/` against [652b0d5b7](https://github.com/leanEthereum/leanVM/tree/652b0d5b70044988073c5ebb1ae542adae741809) and requires a clean tracked source tree. It inserts the original `run_at`, `cell_at`, `store`, `put`, `bump`, `put_counted`, `from_scalar` and `F192::new` bodies, the fetch counter update, the `Op::Set` arm and the step increment into [step.rt.in](step.rt.in). Run `python3 scripts/leanisa/extract.py` to inspect the resulting code.

For XOR the extractor specializes the shared XOR/MUL arm at `is_xor = true`. It retains the three address checks, both calls to the extracted `read`, the destination write, trace construction, XOR row append and PC increment. It resolves `va + vb` to the extracted [F192::add](../../crates/prover/primitives/src/field/gf2_64x3.rs#L201) body. The MUL-only inference path is excluded. The two-step wrapper calls the two dispatch functions in order and passes through the first result and updated state.

The contract starts after dispatch selection. The pair assumes the program dispatches the specified instructions consecutively in the serial machine, with no intervening effect from a hint, halt or stop. Each executed PC is in a visit array of at most 2^30 entries, its visit count is bounded by the preceding step count, and the step count is below 2^27. The pair checks the prerequisites for a second fetch only when SET can succeed. The witness theorems require the image to cover the referenced addresses. Each accessed cell must be covered, unlinked and have counter headroom. [Budget.antt](proofs/Budget.antt) derives sufficient initial bounds even when all four accesses coincide.

The physical page and slot formulas index a flat vector. Fresh cells may be represented by a zero extension. The proof checks arithmetic, indices and the unreachability of a panicking replacement for linked propagation. The projected error keeps the fault kind and omits source locations. On failure the local counts describe the point of failure. The outer loop handles the returned state separately.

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

For a prebuilt cache add `--cache PATH` pointing to the trusted Bazel output directory with `rattle`, `library/` and `bazel/`. The script checks the compiler bytes. Each run uses fresh output directories. The negative controls change individual operations, including source selection, log updates, trace counters and the handoff between dispatches. Separate controls change the conclusions of the SET, XOR and composition theorems. Each must fail the intended proof.

Add `--rust` for the [official executor tests](official.rs) or run them separately. They use a temporary copy with a test-only module appended to reach private trace and address helpers. Production code stays unchanged. The runner defaults to Rust `nightly-2026-08-15` and uses locked offline dependencies.

```bash
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
cargo fetch --locked
python3 -B scripts/leanisa/check_rust.py
```
