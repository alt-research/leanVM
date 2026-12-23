import IvWord

/-!
# The byte stream of the program word callback

The theorem `NativeVm.Equiv.ivBytes` in `formal/Proofs/lean_vm_asm/NativeVm/Equiv/Verify.lean`
identifies the prefix hashed by the Lean model. Here the word contract determines the
entire buffer, including the seven bytes read beyond that prefix in the last word.
-/

namespace Rattle

open NativeVm.Model LeanVM.Protocol.KeccakHash

/-- The nine ASCII bytes of `leanvm-v1` followed by each word in little-endian order. -/
def message (xs : List UInt64) : List UInt8 :=
  [108, 101, 97, 110, 118, 109, 45, 118, 49] ++ xs.flatMap wordBytes

/-- The input length in bytes, independent of the backing array length. -/
theorem message_length (xs : List UInt64) : (message xs).length = 9 + 8 * xs.length := by
  have h : (xs.flatMap wordBytes).length = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, show (wordBytes a).length = 8 by rfl]
      omega
  rw [message, List.length_append, h]
  rfl

private def top (a : UInt64) := (a >>> 56).toUInt8
private def join (a b : UInt64) := (a >>> 56) ||| (b <<< 8)

-- Byte seven of b carries into the next output word.
private theorem carry (a b : UInt64) :
    wordBytes (join a b) ++ [top b] = top a :: wordBytes b := by
  simp only [wordBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, trivial⟩
  all_goals
    apply UInt8.toBitVec_inj.mp
    ext i hi
    simp [join, top, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  all_goals
    rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp (disch := omega) only [Bool.false_or, decide_eq_true, decide_eq_false, Bool.true_and,
      Bool.not_false]
  all_goals congr 1 <;> omega

private theorem joined (xs : List UInt64) (a : UInt64) :
    ((List.range (xs.length + 1)).map fun k =>
      join ((a :: (xs ++ [0])).getD k 0) ((xs ++ [0]).getD k 0)).flatMap wordBytes =
      top a :: (xs.flatMap wordBytes ++ List.replicate 7 0) := by
  induction xs generalizing a with
  | nil =>
    change wordBytes (join a 0) ++ [] = _
    rw [List.append_nil]
    refine List.append_cancel_right (bs := [top 0]) ?_
    rw [carry]
    rfl
  | cons b xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
    simp only [List.cons_append, List.getD_cons_succ, List.map_map, Function.comp_def] at ih ⊢
    rw [ih, List.flatMap_cons]
    change wordBytes (join a b) ++ ([top b] ++ _) = _
    rw [← List.append_assoc, carry, List.cons_append, List.append_assoc]
    rfl

/-- The model's complete input buffer, including the zero bytes beyond its byte length. -/
theorem ivWords_bytes (xs : List UInt64) :
    (ivWords xs.toArray).toList.flatMap wordBytes = message xs ++ List.replicate 7 0 := by
  rw [ivWords, Array.toList_append, Array.toList_map, Array.toList_range, List.size_toArray]
  simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, Array.toList_append,
    ← List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.getD_cons_succ]
  simp only [List.flatMap_cons]
  have eq := joined xs (tagLast <<< 56)
  unfold join at eq
  rw [eq]
  rfl

/-- Calling `word` at each requested index gives the model's complete word array. -/
theorem callback_words (xs : List UInt64) (word : Nat → UInt64)
    (h : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k) :
    (List.range (xs.length + 2)).map word = (ivWords xs.toArray).toList := by
  apply List.ext_getElem (by simp [ivWords_size])
  intro i hi hj
  rw [List.getElem_map, List.getElem_range, Array.getElem_toList]
  apply UInt64.toNat_inj.mp
  rw [ivWords_entry, List.toList_toArray]
  exact h i (by simpa using hi)

/-- A callback satisfying the A01 word equation yields exactly the tag, payload and seven zeros. -/
theorem callback_bytes (xs : List UInt64) (word : Nat → UInt64)
    (h : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k) :
    ((List.range (xs.length + 2)).map word).flatMap wordBytes = message xs ++ List.replicate 7 0 := by
  rw [callback_words _ _ h, ivWords_bytes]

/-- The A01 formula converted to 64-bit words supplies the required byte stream. -/
theorem ivWord_bytes (xs : List UInt64) :
    ((List.range (xs.length + 2)).map fun k =>
      (ivWord (xs.map UInt64.toNat) k).toUInt64).flatMap wordBytes =
        message xs ++ List.replicate 7 0 := by
  apply callback_bytes
  intro k hk
  have hi : k < (ivWords xs.toArray).size := by simpa [ivWords_size] using hk
  have eq := ivWords_entry xs.toArray k hi
  rw [List.toList_toArray] at eq
  rw [← eq]
  simp

/-- The requested byte count excludes the seven unused bytes before the hash pads the message. -/
theorem fiatShamirIv_message (xs : List UInt64) :
    fiatShamirIv xs.toArray = keccak256 (message xs) := by
  rw [fiatShamirIv, ivWords_bytes, List.size_toArray, List.take_left' (message_length xs)]

end Rattle

/-- info: 'Rattle.message_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.message_length

/-- info: 'Rattle.ivWords_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.ivWords_bytes

/-- info: 'Rattle.callback_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.callback_words

/-- info: 'Rattle.callback_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.callback_bytes

/-- info: 'Rattle.ivWord_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.ivWord_bytes

/-- info: 'Rattle.fiatShamirIv_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.fiatShamirIv_message
