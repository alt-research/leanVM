# Checking the program passed to the leanVM verifier

The [machine-code theorem](../../formal/Proofs/lean_vm_asm/TCB.md) assumes that the caller supplies the result of [`NativeVm.Model.prepare`](../../formal/Bridge/NativeVm/Model/Program/Prepare.lean). The [Linux binding](../../bindings/rust/src/aggregate.rs) prepares the aggregation guest once. These checks exercise the [hosted Rust code](../../formal/Bridge/rustc_vm/vm/src/program.rs) that constructs those words.

## What the proofs cover

The input to the initial hash starts with the nine bytes of `leanvm-v1`, then the program's little-endian words. For an input of `n` words, the backing array has `n + 2` words. The hash consumes the first `9 + 8n` bytes.

* [IvWord.lean](IvWord.lean) proves the array length and the natural-number expression for every in-bounds entry of the official Lean `ivWords`. It checks the axioms used by each theorem.
* [check_iv.py](check_iv.py) extracts the hosted `iv_word` and its constants from the pinned Rust file. It removes the three host conditions, makes the function public, adds a type and block to the closure, and adds the contracts. It checks that reversing the annotations restores the hosted source. Rattle checks totality and the result against [the AnTT contract](specs/Lib.antt). The [lemmas](proofs/Lib.antt) justify implementing the padded array by indexed reads with a zero default. A control changes one shift in the temporary source and requires the return contract to fail.
* The Rattle executable includes the body of `prepare`, its constants, the hash module and the two tables it reads. The generated crate aliases Rattle's `std` as `alloc` for `Vec` and `BTreeMap`. Its verdict concerns undefined behavior under [Rattle's assumptions](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).

The two encodings of the word contract correspond by manual review. The proofs leave open their translation, the rest of the preparation algorithm, the caller's cache and ABI, and the behavior of the binaries compiled by rustc.

## Run

Run from the leanVM repository root on x86-64 Linux. Put the Lean version from [lean-toolchain](../../formal/Bridge/lean-toolchain) on PATH or set `LEAN_BIN` to its absolute executable path. Use a Rust toolchain that builds the workspace, for example `RUSTUP_TOOLCHAIN=nightly-2026-08-15`. This builds hosted Rust code and leaves the pinned assembly alone.

Use a [Rattle checkout](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56) at `3237c1496bb7566637d2bacf51c67d8c984d4e56`. Set `RATTLE` to the checkout root. Build its compiler and call table following its bootstrap instructions. The checks read trusted Bazel outputs. To populate them in that checkout, run the following command.

```bash
(cd "$RATTLE/rattle" && bazel build //:bootstrapped //library/std //bazel:checked_linux_logic)
```

For a prebuilt cache, add `--cache PATH` pointing to the directory containing `rattle`, `bazel/` and `library/`. The script compares the compiler bytes and checks the checkout revision. Run the proof and small comparison suite with

```bash
python3 scripts/rattle/check_iv.py --rattle "$RATTLE"
```

The full run generates the official verifier corpus and checks the aggregation guest. The scripts build offline. Populate the Cargo caches first if necessary.

```bash
cargo fetch --locked
cargo fetch --locked --manifest-path formal/Proofs/lean_vm/scripts/Cargo.toml
python3 scripts/rattle/check_iv.py --rattle "$RATTLE" --full
```

## What the tests compare

* [compare_prepare.py](compare_prepare.py) runs the official Lean model and the hosted Rust implementation. When run through `check_iv.py` it also runs the Rattle executable. Every length and word must match. The cases cover tag alignment, high bits, padding, equal counts, partial packed words and a block boundary. Use `--fixtures DIR` to supply existing `*/bytecode.bin` files instead of generating the corpus. Different proof rates can share the same program.
* [check_guest.py](check_guest.py) uses the actual `aggregation::unified_guest()`. The [Rust test](guest.rs) checks the IV against the ordinary verifier, checks the word count and decodes each block back to the original program. It checks canonical order, unique positions, zero padding and exhaustion. The reversed-tie test expects a panic from the test decoder. A full run also compares the guest's entire Rust and Rattle outputs. This large guest check does not execute Lean.

Both comparison scripts can run on their own without Rattle. All generated Rust, Rattle and Lean build files go to temporary directories unless a Cargo target directory is supplied for the guest test.
