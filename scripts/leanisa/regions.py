"""Rust regions used by the serial three-instruction projection at 652b0d5b7."""

# Inclusive, one-based lines in the pinned tree, template consumers and review notes.
# Include the branches and wrappers that the projection specializes or replaces.
REGIONS = {
    "crates/prover/lean_vm_core/src/cpu/execute.rs": [
        (83, 84, "constants (all)", "Drop visibility on PAGE_LOG and PAGE. Check flat page indexing."),
        (531, 534, "put_counted (all)", "Copy the body. Count a write only after put succeeds."),
        (611, 620, "store (all)", "Copy the body. Check conflict handling on the projected cells."),
        (674, 684, "read (XOR, MUL_NATIVE)", "Copy the body. Check fresh reads and access counts."),
        (686, 691, "put (all)", "Copy the body. The unlinked premise must rule out spread."),
        (695, 701, "bump (all)", "Copy the body. Check the old count and updated maximum."),
        (750, 752, "cell_at (all)", "Copy the single-cell call to run_at."),
        (755, 762, "run_at (all)", "Copy the body. Check widened address arithmetic and the limit."),
        (985, 986, "at (all)", "Call cell_at directly. Keep the fault and omit its source location."),
        (1252, 1256, "fetch, xor_fetch, mul_fetch (all)", "Copy the visit update into all three steps."),
        (1260, 1263, "dispatch selection (all)", "Supply the selected opcode and specialize is_xor."),
        (1264, 1277, "xor_dispatch, mul_dispatch (XOR, MUL_NATIVE)", "Copy the three address checks in order."),
        (1278, 1288, "infer (MUL_NATIVE)", "Drop !is_xor and fail. Call mul explicitly in a separate helper."),
        (1289, 1303, "xor_dispatch, mul_dispatch (XOR, MUL_NATIVE)", "Use add or mul. Select the row by opcode."),
        (1304, 1305, "xor_dispatch (XOR)", "Keep the XOR row append. The row hook is a no-op."),
        (1306, 1306, "xor_dispatch, mul_dispatch (XOR, MUL_NATIVE)", "Separate the two row branches."),
        (1307, 1308, "mul_dispatch (MUL_NATIVE)", "Keep the MUL row append. The row hook is a no-op."),
        (1309, 1311, "xor_dispatch, mul_dispatch (XOR, MUL_NATIVE)", "Keep the shared PC increment."),
        (1312, 1322, "dispatch (SET_CONSTANT)", "Copy the SET arm. The row hook is a no-op."),
        (1472, 1472, "increment, xor_increment, mul_increment (all)", "Copy the successful step increment."),
    ],
    "crates/prover/lean_vm_core/src/cpu/hints.rs": [
        (10, 10, "constants (all)", "Drop visibility on MAX_CELLS. Check the bound against MAX_STACKED_LOG."),
    ],
    "crates/prover/lean_vm_core/src/cpu/mod.rs": [
        (371, 373, "from_scalar (SET_CONSTANT)", "Copy the conversion. Check the three limbs in order."),
    ],
    "crates/prover/primitives/src/field/gf2_64x3.rs": [
        (55, 57, "new (SET_CONSTANT, MUL_NATIVE)", "Copy the constructor for projected F192 words."),
        (73, 75, "is_zero (MUL_NATIVE)", "Copy the zero check used by infer."),
        (178, 184, "frobenius (MUL_NATIVE)", "Copy the conjugation used by inv."),
        (193, 198, "norm (MUL_NATIVE)", "Use mul explicitly. Replace the base inverse and scaling with kinv and kmul."),
        (204, 210, "add (XOR)", "Copy the limb-wise XOR body as an explicit method."),
        (1154, 1167, "karatsuba (MUL_NATIVE)", "Use the portable fold with kmul and F192::new. Review wide reduction."),
    ],
    "crates/verifier/src/field.rs": [
        (75, 92, "chain (MUL_NATIVE)", "Use the scalar inverse chain. Replace self, sq and * with a, sq_n and kmul."),
    ],
    "crates/verifier/src/layout.rs": [
        (102, 102, "log (all)", "Copy MAX_STACKED_LOG into the projected verifier module."),
    ],
}
