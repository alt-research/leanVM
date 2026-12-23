import Order
import Decode

/-!
# The stream at the boundary of the Rattle proof

For a full or partial block, the count and order conditions and the natural-number
word equations determine the official encoded stream. Reading that stream recovers
the ordered groups and leaves any following words alone.
-/

namespace Rattle

open NativeVm.Model

private def packedWord (ps : List Nat) : Nat :=
  ps.foldr (fun p w => (w * 2 ^ 16 % 2 ^ 64) ||| p) 0

private theorem packed_eq (ps : List Nat) (bound : ∀ p ∈ ps, p < 2 ^ blockLog) :
    ((chunksOf 4 ps).map packPositions).map UInt64.toNat = (chunksOf 4 ps).map packedWord := by
  by_cases h : ps = []
  · subst ps
    simp [chunksOf]
  rw [chunksOf, dite_eq_right (by simp [h])]
  simp only [List.map_cons]
  rw [packPositions_word _ (fun p hp => bound p (List.mem_of_mem_take hp)),
    packed_eq (ps.drop 4) (fun p hp => bound p (List.mem_of_mem_drop hp))]
  rfl
termination_by ps.length
decreasing_by
  rw [List.length_drop]
  have := List.length_pos_iff.mpr h
  omega

/-- The natural-number representation of the rows from the AnTT contract. -/
def streamRows : List (UInt64 × List Nat) → List Nat
  | [] => []
  | (v, ps) :: gs =>
    v.toNat :: ps.length :: ((chunksOf 4 ps).map packedWord ++ streamRows gs)

private theorem rows_eq (gs : List (UInt64 × List Nat))
    (bound : ∀ g ∈ gs, g.2.length.toUInt64.toNat = g.2.length ∧ ∀ p ∈ g.2, p < 2 ^ blockLog) :
    (gs.flatMap (fun g => g.1 :: g.2.length.toUInt64 ::
      (chunksOf packedPositions g.2).map packPositions)).map UInt64.toNat = streamRows gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨count, range⟩, rest⟩ := List.forall_mem_cons.mp bound
    rw [List.flatMap_cons, List.map_append, ih rest]
    simp only [packedPositions, List.map_cons, count, packed_eq _ range, List.cons_append, streamRows]

private theorem byLookup (xs : List (UInt64 × List Nat)) (v : UInt64) (ps : List Nat)
    (unique : (xs.map Prod.fst).Nodup) : (v, ps) ∈ xs ↔ xs.lookup v = some ps := by
  induction xs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨key, atKey⟩ := g
    simp only [List.map_cons, List.nodup_cons] at unique
    by_cases h : v = key
    · subst v
      have absent : (key, ps) ∉ gs := fun hm => unique.1 (List.mem_map_of_mem hm)
      simp [absent, eq_comm]
    · simp [List.lookup_cons, h, beq_eq_false_iff_ne.mpr h, ih unique.2]

private theorem groupsNodup {xs : List (UInt64 × List Nat)}
    (unique : (xs.map Prod.fst).Nodup) : xs.Nodup :=
  (List.pairwise_map.mp unique).imp (fun ne eq => ne (congrArg Prod.fst eq))

/-- For a block of at most 8192 words, start with distinct keys and the membership
lookup equation. Any permutation ordered by count and then unsigned key that emits
the specified rows produces the official encoding and leaves the suffix untouched. -/
theorem canonical_stream (block words suffix : List UInt64) (input groups : List (UInt64 × List Nat))
    (size : block.length ≤ 2 ^ blockLog)
    (keys : (input.map Prod.fst).Nodup)
    (lookup : ∀ v, input.lookup v =
      if v ≠ 0 ∧ v ∈ block then some ((block.zipIdx.filter (·.1 == v)).map (·.2)) else none)
    (perm : input.Perm groups)
    (ordered : groups.Pairwise (fun a b =>
      a.2.length < b.2.length ∨ (a.2.length = b.2.length ∧ a.1 < b.1)))
    (emitted : words.map UInt64.toNat = groups.length :: streamRows groups) :
    words = blockWords block ∧ decodeBlock (words ++ suffix) = some (groups, suffix) := by
  have distinct := blockMembers_distinct block
  have same : input.Perm (blockMembers block) := by
    apply (List.perm_ext_iff_of_nodup (groupsNodup keys) (groupsNodup distinct)).mpr
    rintro ⟨v, ps⟩
    rw [byLookup _ _ _ keys, byLookup _ _ _ distinct, lookup, blockMembers_lookup]
  have unique := blockMembers_unique block groups (perm.symm.trans same) ordered
  subst groups
  have eq : words = blockWords block := by
    apply (List.map_inj_right (fun _ _ => UInt64.toNat_inj.mp)).mp
    obtain ⟨count, bound⟩ := blockWords_counts block size
    rw [emitted, blockWords, List.map_cons, count, rows_eq _ bound]
  exact ⟨eq, eq.symm ▸ decodeBlock_blockWords block suffix size⟩

-- Exercise every premise on a tie and a repeated word. The index zero is data.
example :
    let block : List UInt64 := [9, 7, 9, 5]
    let words : List UInt64 := [3, 5, 1, 3, 7, 1, 1, 9, 2, 0x0002_0000]
    let groups : List (UInt64 × List Nat) := [(5, [3]), (7, [1]), (9, [0, 2])]
    words = blockWords block ∧ decodeBlock (words ++ [77]) = some (groups, [77]) := by
  intro block words groups
  have h : blockMembers block = groups := by
    simp [blockMembers, block, groups, List.mergeSort, List.eraseDups_cons, List.zipIdx_cons]
  exact canonical_stream block words [77] (blockMembers block) groups
    (by decide +kernel) (blockMembers_distinct block) (blockMembers_lookup block)
    (List.Perm.of_eq h) (by rw [← h]; exact blockMembers_order block) (by decide +kernel)

-- A single position uses one lane. The next lane must be zero.
example : decodeBlock [1, 7, 1, 0x0001_0000] = none := by decide +kernel

end Rattle

/-- info: 'Rattle.canonical_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.canonical_stream
