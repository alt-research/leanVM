import PackPositions
import BlockMembers

/-!
# Exact consumption of prepared blocks

The reader extracts positions from low to high and checks every unused lane for zero.
It uses the encoded counts to delimit groups and the bytecode length to delimit blocks.
The round trips preserve an arbitrary suffix, including the next block's first word.
-/

namespace Rattle

open NativeVm.Model

private abbrev Group := UInt64 × List Nat

private def lane (word : UInt64) (i : Nat) := word.toNat / 2 ^ (i * 16) % 2 ^ 16

/-- For `n ≤ packedPositions`, read the first `n` lanes only if every unused lane is zero. -/
private def readPacked (word : UInt64) (n : Nat) : Option (List Nat) :=
  if (List.range packedPositions).all (fun i => i < n || lane word i == 0) then
    some ((List.range n).map (lane word))
  else none

private theorem readPacked_pack (ps : List Nat) (short : ps.length ≤ packedPositions)
    (bound : ∀ p ∈ ps, p < 2 ^ blockLog) :
    readPacked (packPositions ps) ps.length = some ps := by
  unfold readPacked
  have lanes (i : Nat) (hi : i < packedPositions) :
      lane (packPositions ps) i = ps.getD i 0 := packPositions_lane ps bound i hi
  split
  next =>
    congr 1
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map, List.getElem_range, lanes i (Nat.lt_of_lt_of_le hi short),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  next bad =>
    exfalso
    apply bad
    rw [List.all_eq_true]
    intro i hi
    rw [lanes i (List.mem_range.mp hi)]
    by_cases h : i < ps.length
    · simp [h]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- Read exactly `n` positions, returning the words that follow the last packed word. -/
private def readPositions : Nat → List UInt64 → Option (List Nat × List UInt64)
  | 0, ws => some ([], ws)
  | _ + 1, [] => none
  | n + 1, w :: ws => do
    let front ← readPacked w (min packedPositions (n + 1))
    let (back, rest) ← readPositions (n + 1 - packedPositions) ws
    return (front ++ back, rest)

private theorem readPositions_pack (ps : List Nat) (suffix : List UInt64)
    (bound : ∀ p ∈ ps, p < 2 ^ blockLog) :
    readPositions ps.length ((chunksOf packedPositions ps).map packPositions ++ suffix) =
      some (ps, suffix) := by
  by_cases h : ps = []
  · subst ps
    simp [chunksOf, readPositions]
  have pos := List.length_pos_iff.mpr h
  have front := readPacked_pack (ps.take packedPositions) (List.length_take_le _ _)
    (fun p hp => bound p (List.mem_of_mem_take hp))
  have back := readPositions_pack (ps.drop packedPositions) suffix
    (fun p hp => bound p (List.mem_of_mem_drop hp))
  rw [List.length_take] at front
  rw [List.length_drop] at back
  rw [chunksOf, dite_eq_right (by simp [h, packedPositions]), List.map_cons, List.cons_append]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hn] at front back ⊢
  simp [readPositions, front, back]
termination_by ps.length
decreasing_by
  rw [List.length_drop]
  unfold packedPositions
  omega

/-- Read each key and its position count before reading the positions. -/
private def readGroups : Nat → List UInt64 → Option (List Group × List UInt64)
  | 0, ws => some ([], ws)
  | n + 1, v :: k :: ws => do
    let (ps, rest) ← readPositions k.toNat ws
    let (gs, tail) ← readGroups n rest
    return ((v, ps) :: gs, tail)
  | _ + 1, _ => none

private def groupWords (g : Group) : List UInt64 :=
  g.1 :: g.2.length.toUInt64 :: (chunksOf packedPositions g.2).map packPositions

private theorem count_exact {n : Nat} (h : n ≤ 2 ^ blockLog) : n.toUInt64.toNat = n :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

private theorem readGroups_encode (groups : List Group) (suffix : List UInt64)
    (bound : ∀ g ∈ groups, g.2.length.toUInt64.toNat = g.2.length ∧ ∀ p ∈ g.2, p < 2 ^ blockLog) :
    readGroups groups.length (groups.flatMap groupWords ++ suffix) = some (groups, suffix) := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨short, pos⟩, rest⟩ := List.forall_mem_cons.mp bound
    rw [List.length_cons, List.flatMap_cons, List.append_assoc]
    simp only [groupWords, List.cons_append, readGroups, short,
      readPositions_pack g.2 _ pos, Option.bind_eq_bind, Option.bind_some]
    rw [ih rest]
    rfl

/-- Read one group count and the groups it describes, leaving the remaining words untouched. -/
def decodeBlock : List UInt64 → Option (List (UInt64 × List Nat) × List UInt64)
  | [] => none
  | k :: ws => readGroups k.toNat ws

private theorem groups_bound (block : List UInt64) : (blockMembers block).length ≤ block.length := by
  rw [← List.length_map (Prod.fst : Group → UInt64)]
  apply (blockMembers_distinct block).length_le_of_subset
  intro v hv
  simp only [blockMembers, List.mem_map, List.mem_mergeSort, List.mem_eraseDups,
    List.mem_filter] at hv
  obtain ⟨_, ⟨_, ⟨hs, _⟩, rfl⟩, rfl⟩ := hv
  exact hs

/-- For each full or partial block, the group count and each position count fit exactly in
one word. Every position fits in the index range of a full block. -/
theorem blockWords_counts (block : List UInt64) (h : block.length ≤ 2 ^ blockLog) :
    (blockMembers block).length.toUInt64.toNat = (blockMembers block).length ∧
    ∀ g ∈ blockMembers block, g.2.length.toUInt64.toNat = g.2.length ∧
      ∀ p ∈ g.2, p < 2 ^ blockLog := by
  refine ⟨count_exact (Nat.le_trans (groups_bound block) h), ?_⟩
  intro g hg
  obtain ⟨_, _, sorted, range⟩ := blockMembers_group hg
  have nd : g.2.Nodup := sorted.imp Nat.ne_of_lt
  have len := nd.length_le_of_subset (l₂ := List.range block.length)
    (fun p hp => List.mem_range.mpr (range p hp))
  rw [List.length_range] at len
  exact ⟨count_exact (Nat.le_trans len h), fun p hp => Nat.lt_of_lt_of_le (range p hp) h⟩

/-- Any full or partial block reads back as its exact ordered groups, consuming only its words.
This includes an all-zero block, whose only word is the zero group count. -/
theorem decodeBlock_blockWords (block suffix : List UInt64) (h : block.length ≤ 2 ^ blockLog) :
    decodeBlock (blockWords block ++ suffix) = some (blockMembers block, suffix) := by
  change readGroups (blockMembers block).length.toUInt64.toNat
    ((blockMembers block).flatMap groupWords ++ suffix) = _
  obtain ⟨count, groups⟩ := blockWords_counts block h
  rw [count]
  exact readGroups_encode _ _ groups

private def readBlocks (width : Nat) (hw : 0 < width) (n : Nat) (words : List UInt64) :
    Option (List (List (UInt64 × List Nat)) × List UInt64) :=
  if n = 0 then some ([], words) else do
    let (gs, rest) ← decodeBlock words
    let (tail, suffix) ← readBlocks width hw (n - width) rest
    return (gs :: tail, suffix)
termination_by n
decreasing_by omega

private theorem readBlocks_encode (width : Nat) (hw : 0 < width) (bound : width ≤ 2 ^ blockLog)
    (bytecode suffix : List UInt64) :
    let blocks := chunksOf width bytecode
    readBlocks width hw bytecode.length (blocks.flatMap blockWords ++ suffix) =
      some (blocks.map blockMembers, suffix) := by
  dsimp only
  by_cases h : bytecode = []
  · subst bytecode
    simp [chunksOf, readBlocks]
  have hn := List.length_pos_iff.mpr h
  have tail := readBlocks_encode width hw bound (bytecode.drop width) suffix
  dsimp only at tail
  rw [List.length_drop] at tail
  rw [chunksOf, dite_eq_right (by simp [h, Nat.ne_of_gt hw]), List.flatMap_cons, List.append_assoc,
    readBlocks, ite_eq_right (Nat.ne_of_gt hn)]
  have short := Nat.le_trans (List.length_take_le width bytecode) bound
  simp only [decodeBlock_blockWords _ _ short, Option.bind_eq_bind, Option.bind_some]
  rw [tail]
  rfl
termination_by bytecode.length
decreasing_by
  rw [List.length_drop]
  omega

/-- Read the blocks for a bytecode of `n` words after the header. A nonempty final
fragment takes one block even when it is shorter than the block size. -/
def decodeBlocks (n : Nat) (words : List UInt64) :=
  readBlocks (2 ^ blockLog) (by decide) n words

/-- Given the bytecode length, reading the concatenated block stream returns every group's
positions in order and exactly the original suffix. An empty suffix gives exact exhaustion. -/
theorem decodeBlocks_blockWords (bytecode suffix : List UInt64) :
    let blocks := chunksOf (2 ^ blockLog) bytecode
    decodeBlocks bytecode.length (blocks.flatMap blockWords ++ suffix) =
      some (blocks.map blockMembers, suffix) :=
  readBlocks_encode (2 ^ blockLog) (by decide) (Nat.le_refl _) bytecode suffix

/-- After skipping the fixed header, the bytecode length suffices to read all groups
from the official prepared program, with no unused words. -/
theorem decodeBlocks_prepare (bytecode : List UInt64) :
    decodeBlocks bytecode.length ((prepare bytecode).drop programHeader) =
      some ((chunksOf (2 ^ blockLog) bytecode).map blockMembers, []) := by
  have header : programHeader = (fiatShamirIv bytecode.toArray).toList.length + 1 := by
    simp [programHeader]
  rw [prepare, header, List.drop_length_add_append]
  simpa using decodeBlocks_blockWords bytecode []

end Rattle

/-- info: 'Rattle.blockWords_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockWords_counts

/-- info: 'Rattle.decodeBlock_blockWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.decodeBlock_blockWords

/-- info: 'Rattle.decodeBlocks_blockWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.decodeBlocks_blockWords

/-- info: 'Rattle.decodeBlocks_prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.decodeBlocks_prepare
