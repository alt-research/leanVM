# Serial SET_CONSTANT, XOR, MUL_NATIVE and their composition

The [leanISA specification](../../doc/leanvm/body/02-vm-specification.tex) fixes the memory witness for the entire execution. The [Rust executor](../../crates/prover/lean_vm_core/src/cpu/execute.rs) constructs a partial assignment as it runs. Rattle checks the selected instruction bodies, and AnTT relates their postconditions to the fixed-memory equations. The proofs run independently of the upstream Lean definitions and theorems. A separate arithmetic example checks a published Rust test vector.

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

## MUL_NATIVE

The [MUL contract](specs/Lib.antt) checks all addresses before touching data memory. The executor can infer one missing factor when the destination and exactly one source are already written.

| Situation | Projected execution |
| --- | --- |
| An address exceeds the limit | Return `OutOfMemory` before reading or filling a cell. |
| Inference needs a zero divisor | Return `BackSolveThroughZero`, even when the stored product is zero. |
| Inference needs a nonzero divisor | Fill the missing factor with the stored product times the computed inverse. This write adds no access count or fresh-read diagnostic. |
| Both factors were supplied or inference finished | Read both factors, multiply again and perform the counted write. A different value at the destination causes a conflict. |
| An input remains unwritten | The serial machine reads zero from the initialized cell, records a diagnostic and fixes that cell. The prover refuses a nonempty diagnostic log. |

[written-mul](proofs/Mul.antt) proves both directions for assigned sources. For every image covering the referenced addresses, success and agreement with the post-state are equivalent to legal addresses, prior agreement and `W[c] = W[a] * W[b]`. The product is the 192-bit field operation. The [general theorem](proofs/Mul.antt) also covers fresh reads and inference. It requires the image to respect the values chosen by these operations and excludes the zero-divisor error. It proves the final equation by the executor's recheck, without assuming that the computed inverse cancels.

### Arithmetic and its assumptions

* [Arithmetic.antt](proofs/Arithmetic.antt) proves the base-field recurrence equal to a schoolbook sum of selected powers, with reduction by `x^64 + x^4 + x^3 + x + 1`. The cubic product agrees with a sum of three scaled terms reduced by `y^3 + y + 1`.
* [Karatsuba.antt](proofs/Karatsuba.antt) proves that the six-product expression over reduced coefficients equals this cubic product. It also proves that the two-fold reduction distributes over XOR. The wide-product version requires the stated correspondence of the wide primitive followed by reduction to the checked base product.
* The Rattle inverse meets the explicitly defined conjugation, norm and squaring chain in [the arithmetic specification](specs/Arithmetic.antt). The stronger cancellation and uniqueness proofs take an explicit `Laws` argument. It packages associativity, commutativity, absence of zero divisors, Frobenius multiplicativity and the base-field Fermat law. These five properties are hypotheses. No axiom supplies them to the operational proof.
* [Solve.antt](proofs/Solve.antt) uses those laws and bounded witness limbs to remove the inferred-value condition for a nonzero known factor, in either order. It retains the executor's zero-divisor rejection. The bare multiplication equation could hold even where the executor refuses to infer a factor.

## SET followed by XOR and MUL

Let `d` be the SET target, `x, y, z` the XOR addresses, and `a, b, c` the MUL addresses. Assume the referenced addresses fit the image. The XOR inputs can come from SET or an earlier assignment. Either factor can come from SET, XOR or an earlier assignment. Under these supplied-input conditions, [supplied-triple](proofs/Triple.antt) proves

```text
success with (pc + 3, fp, steps + 3) and W agrees with M'
    iff
all effective addresses are below 2^28 and W agrees with M
and W[d] = (k0, k1, k2)
and W[z] = W[x] XOR W[y]
and W[c] = W[a] * W[b].
```

The [general composition proof](proofs/Triple.antt) tracks zero-filled reads and the inferred factor. [MulWitness.antt](proofs/MulWitness.antt) states the image relation independently of the machine representation. [solved-triple](proofs/Solve.antt) gives the conditional version for inference. The checked wrapper passes each step's memory, visits and registers to the next dispatch. A failed SET or XOR prevents the MUL fetch. A failing MUL retains the completed prefix and emits no MUL row.

[MulBudget.antt](proofs/MulBudget.antt) counts all seven accesses with multiplicity and shows that an inferred write does not add an eighth. It derives sufficient initial counter bounds for all address overlaps. For a successful triple, the diagnostic log stays unchanged exactly when XOR had both inputs and MUL had both factors or inferred the missing one. Earlier diagnostics remain in the log.

The [checked examples](main.rt) include a forward calculation of `y^2 * (1 + y^2) = y` and a back-fill of the unknown factor in `y * ? = y`.

## Connection to Rust

[extract.py](extract.py) checks the Git tree of `crates/` against [652b0d5b7](https://github.com/leanEthereum/leanVM/tree/652b0d5b70044988073c5ebb1ae542adae741809) and requires a clean tracked source tree. It inserts the original `run_at`, `cell_at`, `store`, `put`, `bump`, `put_counted`, `from_scalar` and `F192::new` bodies, the fetch counter update, the `Op::Set` arm and the step increment into [step.rt.in](step.rt.in). Run `python3 scripts/leanisa/extract.py` to inspect the resulting code.

The extractor specializes the shared XOR/MUL arm in both directions. It retains the address checks, ordered reads, counted write, trace construction, row append and PC increment. It resolves addition to the extracted [F192::add](../../crates/prover/primitives/src/field/gf2_64x3.rs#L201). For MUL it factors the conditional inference code into a checked helper, projects diagnostic errors onto fault kinds and resolves multiplication explicitly.

[The arithmetic projection](arithmetic.rt.in) extracts `is_zero`, `frobenius`, the norm products and the [portable six-product expression](../../crates/prover/primitives/src/field/gf2_64x3.rs#L1154). It reduces each base product before the XORs and uses the [scalar verifier's addition chain](../../crates/verifier/src/field.rs#L75) for base inversion. The projection replaces the host's optimized carry-less multiplication, SIMD and lookup tables. The full source-to-model and native machine-code equivalences remain open.

The contract starts after dispatch selection. Both wrappers assume consecutive serial dispatches with no intervening effect from a hint, halt or stop. Each executed PC is in a visit array of at most 2^30 entries, its visit count is bounded by the preceding step count, and the step count is below 2^27. The wrappers require room for the next fetch only if the prefix can succeed. Each accessed cell must be covered, unlinked and have counter headroom. The image equivalences require the stated readiness and initialization hypotheses, including those on the hypothetical intermediate memory. The early-stop theorems need no readiness premise for a skipped dispatch.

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

For a prebuilt cache add `--cache PATH` pointing to the trusted Bazel output directory with `rattle`, `library/` and `bazel/`. The script checks the compiler bytes. Each run uses fresh output directories. Negative controls change individual operations, including the reduction constant, inverse chain, inferred operand, zero error, arithmetic operator, trace counters and handoff between dispatches. Other controls change theorem conclusions. Each must fail the intended proof.

Add `--rust` for [arithmetic comparison](compare_arithmetic.py) and the [official executor tests](official.rs). The former compares a Rattle verdict executable with native Rust on zero, one, all-ones, basis and dense inputs. The latter use a temporary copy with a test-only module appended to reach private trace and address helpers. They include proof generation and verification on the real Rust path. Production code stays unchanged. The runner defaults to Rust `nightly-2026-08-15` and uses locked offline dependencies.

```bash
export RUSTUP_TOOLCHAIN=nightly-2026-08-15
cargo fetch --locked
python3 -B scripts/leanisa/check.py --rattle "$RATTLE" --rust
```
