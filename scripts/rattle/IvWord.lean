import NativeVm.Model.Program.Prepare

/-!
# The word contract for program preparation

Express the entries of the official `ivWords` array with the natural numbers and lists
of the AnTT contract in `specs/Lib.antt`. The two contract texts are compared by review.
-/

namespace Rattle

open NativeVm.Model

def ext (xs : List Nat) (i : Nat) : Nat :=
  ((0x31 * 2 ^ 56) :: (xs ++ [0])).getD i 0

def ivWord (xs : List Nat) (k : Nat) : Nat :=
  if k = 0 then 0x762d6d766e61656c
  else (ext xs (k - 1) / 2 ^ 56) ||| (ext xs k * 2 ^ 8 % 2 ^ 64)

private theorem wordAt (a : Array UInt64) (i : Nat) :
    (a.getD i 0).toNat = (a.toList.map UInt64.toNat).getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  cases a[i]? <;> rfl

private theorem extended (a : Array UInt64) (i : Nat) :
    ((#[tagLast <<< 56] ++ a ++ #[0]).getD i 0).toNat = ext (a.toList.map UInt64.toNat) i := by
  rw [wordAt]
  simp only [Array.toList_append, List.map_append, ext]
  rfl

/-- The tag occupies a full word plus one byte, including for an empty program. -/
theorem ivWords_size (a : Array UInt64) : (ivWords a).size = a.size + 2 := by
  simp only [ivWords, Array.size_append, Array.size_map, Array.size_range]
  change 1 + (a.size + 1) = a.size + 2
  omega

/-- Every word of the official IV input satisfies the natural-number contract. -/
theorem ivWords_entry (a : Array UInt64) (k : Nat) (h : k < (ivWords a).size) :
    (ivWords a)[k].toNat = ivWord (a.toList.map UInt64.toNat) k := by
  cases k with
  | zero =>
    simp only [ivWords, Array.getElem_append_left (show 0 < #[tagLow].size by decide)]
    rfl
  | succ i =>
    simp only [ivWords, Array.getElem_append_right (show #[tagLow].size ≤ i + 1 by
      exact Nat.succ_le_succ (Nat.zero_le i)), Array.getElem_map, Array.getElem_range,
      UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, extended]
    rfl

end Rattle

/-- info: 'Rattle.ivWords_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.ivWords_size

/-- info: 'Rattle.ivWords_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.ivWords_entry
