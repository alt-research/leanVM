import NativeVm.Model.Program.Prepare

/-!
# Block-relative positions in a prepared program

The first position occupies the low 16 bits. A zero in a lane can denote either a
position or padding, so the caller must retain the count separately.
-/

namespace Rattle

open NativeVm.Model

private theorem pack_cons (p : Nat) (xs : List Nat) (hp : p < 2 ^ blockLog) :
    (packPositions (p :: xs)).toNat = ((packPositions xs).toNat <<< 16) % 2 ^ 64 ||| p := by
  have hp64 : p.toUInt64.toNat = p := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hp (by decide))
  change ((packPositions xs <<< 16) ||| p.toUInt64).toNat = _
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hp64]
  rfl

/-- For positions in a block, the packed word equals the right fold that shifts the
accumulator by 16 bits modulo 2^64 and inserts the position in its low bits. -/
theorem packPositions_word (xs : List Nat) (bound : ∀ p ∈ xs, p < 2 ^ blockLog) :
    (packPositions xs).toNat =
      xs.foldr (fun p w => (w * 2 ^ 16 % 2 ^ 64) ||| p) 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hp, rest⟩ := List.forall_mem_cons.mp bound
    rw [pack_cons p xs hp, Nat.shiftLeft_eq, List.foldr_cons, ih rest]

private theorem position_high {p j : Nat} (hp : p < 2 ^ blockLog) (hj : 16 ≤ j) :
    p.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hj)))

private theorem position_bit (xs : List Nat) (bound : ∀ p ∈ xs, p < 2 ^ blockLog)
    (i j : Nat) (hi : i < packedPositions) (hj : j < 16) :
    (packPositions xs).toNat.testBit (j + i * 16) = (xs.getD i 0).testBit j := by
  induction xs generalizing i with
  | nil => simp [packPositions]
  | cons p xs ih =>
    obtain ⟨hp, rest⟩ := List.forall_mem_cons.mp bound
    have inWord : j + i * 16 < 64 := by
      unfold packedPositions at hi
      omega
    rw [pack_cons p xs hp, Nat.testBit_or, Nat.testBit_mod_two_pow,
      decide_eq_true inWord, Bool.true_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [Nat.not_le.mpr hj]
    | succ i =>
      have lo : j + (i + 1) * 16 ≥ 16 := by omega
      rw [decide_eq_true lo, Bool.true_and, position_high hp lo, Bool.or_false,
        List.getD_cons_succ, show j + (i + 1) * 16 - 16 = j + i * 16 by omega]
      exact ih rest i (by omega)

/-- For positions in a block, each of the four lanes holds the corresponding position
or zero when the list ends before that lane. -/
theorem packPositions_lane (xs : List Nat) (bound : ∀ p ∈ xs, p < 2 ^ blockLog)
    (i : Nat) (hi : i < packedPositions) :
    (packPositions xs).toNat / 2 ^ (i * 16) % 2 ^ 16 = xs.getD i 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 16
  · rw [decide_eq_true hj, Bool.true_and, position_bit xs bound i j hi hj]
  · have h : xs.getD i 0 < 2 ^ blockLog := by
      rw [List.getD_eq_getElem?_getD]
      cases e : xs[i]? with
      | none => decide
      | some p => exact bound p (List.mem_of_getElem? e)
    rw [decide_eq_false hj, Bool.false_and, position_high h (Nat.le_of_not_gt hj)]

end Rattle

/-- info: 'Rattle.packPositions_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.packPositions_word

/-- info: 'Rattle.packPositions_lane' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.packPositions_lane
