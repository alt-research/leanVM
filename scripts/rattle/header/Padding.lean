import Bytes

/-!
# The last rate block of the program IV

Match the two lane updates in the hosted `keccak256_words` to the byte operations
in `LeanVM.Protocol.KeccakHash.padBlock`. A message of 9 + 8n bytes stops one
byte into a lane. Both updates can target lane 16.
-/

namespace Rattle

open LeanVM.Protocol.KeccakHash

private theorem lane_bit (bs : List UInt8) (i k j : Nat) (hk : k < 8) (hj : j < 8) :
    (littleEndianLane bs i).toBitVec.getLsbD (8 * k + j) =
      (bs.getD (8 * i + k) 0).toBitVec.getLsbD j := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (disch := omega) [littleEndianLane, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by rfl,
      decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge]

-- Appending zeros doesn't change a read whose default is already zero.
private theorem fill (bs : List UInt8) (p : Nat) (hp : p < 136) :
    (bs ++ List.replicate (136 - bs.length) 0)[p]? = some (bs.getD p 0) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : p < bs.length
  · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_replicate,
      List.getElem?_eq_none (Nat.le_of_not_lt h), ite_eq_left (by omega)]
    rfl

/-- For each byte of the final rate block, use zero after the data, XOR 1 at the
end of the data and XOR 128 at the end of the block. -/
theorem pad_byte (bs : List UInt8) (p : Nat) (hp : p < 136) :
    (padBlock bs).getD p 0 =
      bs.getD p 0 ^^^ (if p = bs.length then (1 : UInt8) else 0) ^^^
        (if p = 135 then (128 : UInt8) else 0) := by
  rw [List.getD_eq_getElem?_getD, padBlock, List.getElem?_modify, List.getElem?_modify, rate, fill bs p hp]
  simp only [padFirst, padLast]
  by_cases h : p = bs.length <;> by_cases e : p = 135 <;> simp_all [eq_comm]

private theorem startMask : ∀ k j : Fin 8,
    (if k.val = 1 then (1 : UInt8) else 0).toBitVec.getLsbD j.val =
      (0x100 : UInt64).toBitVec.getLsbD (8 * k.val + j.val) := by decide +kernel

private theorem endMask : ∀ k j : Fin 8,
    (if k.val = 7 then (128 : UInt8) else 0).toBitVec.getLsbD j.val =
      (0x8000000000000000 : UInt64).toBitVec.getLsbD (8 * k.val + j.val) := by decide +kernel

/-- A tail one byte into a lane uses the low bit of byte 1 in that lane and
the high bit of byte 7 in lane 16. This includes both updates in one lane. -/
theorem pad_lane (bs : List UInt8) (one : bs.length % 8 = 1) (i : Nat) (hi : i < 17) :
    littleEndianLane (padBlock bs) i =
      littleEndianLane bs i ^^^ (if i = bs.length / 8 then (0x100 : UInt64) else 0) ^^^
        (if i = 16 then (0x8000000000000000 : UInt64) else 0) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  obtain ⟨k, j, hk, hj, rfl⟩ :
      ∃ k j, k < 8 ∧ j < 8 ∧ b = 8 * k + j := ⟨b / 8, b%8, by omega, by omega, by omega⟩
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      lane_bit _ _ _ _ hk hj, lane_bit _ _ _ _ hk hj, pad_byte bs _ (by omega),
      UInt8.toBitVec_xor, UInt8.toBitVec_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  congr 1
  · congr 1
    by_cases h : i = bs.length / 8
    · simp only [ite_eq_left h, show 8 * i + k = bs.length ↔ k = 1 by omega]
      exact startMask ⟨k, hk⟩ ⟨j, hj⟩
    · rw [ite_eq_right h, ite_eq_right (show 8 * i + k ≠ bs.length by omega)]
      simp
  · by_cases h : i = 16
    · simp only [ite_eq_left h, show 8 * i + k = 135 ↔ k = 7 by omega]
      exact endMask ⟨k, hk⟩ ⟨j, hj⟩
    · rw [ite_eq_right h, ite_eq_right (show 8 * i + k ≠ 135 by omega)]
      simp

private theorem byte_from_words (words : List UInt64) (i k : Nat) (hk : k < 8) :
    (words.flatMap wordBytes).getD (8 * i + k) 0 = ((words.getD i 0) >>> (8 * k).toUInt64).toUInt8 := by
  induction words generalizing i with
  | nil => simp
  | cons x xs ih =>
    have size : (wordBytes x).length = 8 := rfl
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by omega), wordBytes, List.getElem?_map,
          List.getElem?_eq_getElem (by simpa using hk), List.getElem_range]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by omega), size, show 8 * (i + 1) + k-8 = 8 * i + k by omega,
          ← List.getD_eq_getElem?_getD, ih, List.getD_cons_succ]

private theorem lane_words (words : List UInt64) (i : Nat) :
    littleEndianLane (words.flatMap wordBytes) i = words.getD i 0 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  obtain ⟨k, j, hk, hj, rfl⟩ :
      ∃ k j, k < 8 ∧ j < 8 ∧ b = 8 * k + j := ⟨b / 8, b%8, by omega, by omega, by omega⟩
  rw [lane_bit _ _ _ _ hk hj, byte_from_words _ _ _ hk]
  simp [BitVec.getLsbD_ushiftRight, hj, Nat.mod_eq_of_lt (show 8 * k < 64 by omega)]

private theorem lane_congr (bs cs : List UInt8) (i j : Nat)
    (h : ∀ k, k < 8 → bs.getD (8 * i + k) 0 = cs.getD (8 * j + k) 0) :
    littleEndianLane bs i = littleEndianLane cs j := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  obtain ⟨k, t, hk, ht, rfl⟩ :
      ∃ k t, k < 8 ∧ t < 8 ∧ b = 8 * k + t := ⟨b / 8, b%8, by omega, by omega, by omega⟩
  rw [lane_bit _ _ _ _ hk ht, lane_bit _ _ _ _ hk ht, h k hk]

private theorem skip_zeros (bs : List UInt8) (n i : Nat) :
    (bs ++ List.replicate n 0).getD i 0 = bs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i < bs.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, List.getElem?_eq_none (by omega)]
    split <;> rfl

/-- The callback words with a zero default supply every little-endian lane of
the message, including the partial last word and all later zero lanes. -/
theorem callback_lane (xs : List UInt64) (word : Nat → UInt64)
    (h : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k)
    (i : Nat) :
    littleEndianLane (message xs) i = ((List.range (xs.length + 2)).map word).getD i 0 := by
  rw [← lane_words, callback_bytes _ _ h]
  exact lane_congr _ _ _ _ fun _ _ => (skip_zeros _ _ _).symm

-- The first pad byte follows one byte of data in its lane. It is distinct
-- from byte 135 even if both belong to the same 64-bit lane.
private theorem tail_length (xs : List UInt64) :
    ((message xs).drop (136 * ((9 + 8 * xs.length) / 136))).length =
      8 * ((xs.length + 1) % 17) + 1 := by
  rw [List.length_drop, message_length]
  omega

/-- Any of the 17 lanes of any full message block, read from the indexed input. -/
theorem full_lane (xs : List UInt64) (word : Nat → UInt64)
    (h : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k)
    (b i : Nat) (hi : i < 17) :
    littleEndianLane (((message xs).drop (136 * b)).take 136) i =
      ((List.range (xs.length + 2)).map word).getD (17 * b + i) 0 := by
  rw [← callback_lane _ _ h]
  apply lane_congr
  intro k hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [ite_eq_left (by omega), show 136 * b + (8 * i + k) = 8 * (17 * b + i) + k by omega]

/-- Every lane of the final padded rate block. Indexing beyond the callback
buffer yields zero, and the two masks apply in order even when their lanes coincide. -/
theorem final_lane (xs : List UInt64) (word : Nat → UInt64)
    (h : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k)
    (i : Nat) (hi : i < 17) :
    let b := (9 + 8 * xs.length) / 136
    littleEndianLane (padBlock ((message xs).drop (136 * b))) i =
      ((List.range (xs.length + 2)).map word).getD (17 * b + i) 0 ^^^
        (if i = (xs.length + 1) % 17 then (0x100 : UInt64) else 0) ^^^
        (if i = 16 then (0x8000000000000000 : UInt64) else 0) := by
  dsimp only
  rw [pad_lane _ (by rw [tail_length]; omega) i hi, tail_length]
  rw [show (8 * ((xs.length + 1) % 17) + 1) / 8 = (xs.length + 1) % 17 by omega]
  rw [← callback_lane _ _ h]
  congr 2
  apply lane_congr
  intro k hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show 136 * ((9 + 8 * xs.length) / 136) + (8 * i + k) =
      8 * (17 * ((9 + 8 * xs.length) / 136) + i) + k by omega]

end Rattle

/-- info: 'Rattle.pad_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.pad_byte

/-- info: 'Rattle.pad_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.pad_lane

/-- info: 'Rattle.callback_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.callback_lane

/-- info: 'Rattle.full_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.full_lane

/-- info: 'Rattle.final_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.final_lane
