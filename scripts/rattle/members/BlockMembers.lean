import NativeVm.Model.Program.Prepare

/-!
# Membership of positions in a prepared block

The groups in `NativeVm.Model.blockMembers` partition the positions whose words are nonzero.
The statements hold for every block length, including a partial last block. They describe the
order of positions within a group and leave the order of different groups unconstrained.
-/

namespace Rattle

open NativeVm.Model

private def positions (block : List UInt64) (v : UInt64) :=
  (block.zipIdx.filter (·.1 == v)).map (·.2)

private theorem mem_positions {block : List UInt64} {v : UInt64} {i : Nat} :
    i ∈ positions block v ↔ block[i]? = some v := by
  simp [positions, List.mem_zipIdx_iff_getElem?]

private theorem ascending (block : List UInt64) (v : UInt64) :
    (positions block v).Pairwise (· < ·) := by
  unfold positions
  rw [List.pairwise_map]
  apply List.Pairwise.filter
  rw [← List.pairwise_map, List.zipIdx_map_snd]
  exact List.pairwise_lt_range' 1

/-- A group belongs to the block exactly when its key occurs, is nonzero and the group
lists all positions holding that key in scan order. -/
private theorem member {block : List UInt64} {v : UInt64} {ps : List Nat} :
    (v, ps) ∈ blockMembers block ↔ (v ≠ 0 ∧ v ∈ block) ∧ ps = positions block v := by
  simp only [blockMembers, List.mem_mergeSort, List.mem_map, List.mem_eraseDups,
    List.mem_filter, bne_iff_ne, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨hin, hv⟩, rfl, rfl⟩
    exact ⟨⟨hv, hin⟩, rfl⟩
  · rintro ⟨⟨hv, hin⟩, rfl⟩
    exact ⟨v, ⟨hin, hv⟩, rfl, rfl⟩

private theorem distinct : ∀ xs : List UInt64, xs.eraseDups.Nodup
  | [] => by simp
  | v :: xs => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], distinct _⟩
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Each word has at most one group, so a lookup cannot hide a second group. -/
theorem blockMembers_distinct (block : List UInt64) :
    ((blockMembers block).map Prod.fst).Nodup := by
  unfold blockMembers
  dsimp only
  rw [((List.mergeSort_perm _ _).map _).nodup_iff, List.map_map]
  change (List.map (id : UInt64 → UInt64) _).Nodup
  rw [List.map_id_fun]
  exact (List.mergeSort_perm _ _).symm.nodup (distinct _)

/-- Every group has a nonzero key and a nonempty, strictly increasing list of positions
within the block. -/
theorem blockMembers_group {block : List UInt64} {v : UInt64} {ps : List Nat}
    (h : (v, ps) ∈ blockMembers block) :
    v ≠ 0 ∧ ps ≠ [] ∧ ps.Pairwise (· < ·) ∧ ∀ i ∈ ps, i < block.length := by
  obtain ⟨⟨hv, hin⟩, rfl⟩ := member.mp h
  obtain ⟨_, hi⟩ := List.mem_iff_getElem?.mp hin
  refine ⟨hv, List.ne_nil_of_mem (mem_positions.mpr hi), ascending block v, ?_⟩
  intro i hp
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp (mem_positions.mp hp)
  exact lt

/-- A lookup returns the positions of the given word in scan order if it is nonzero and
occurs in the block. A zero or absent word has no group. -/
theorem blockMembers_lookup (block : List UInt64) (v : UInt64) :
    (blockMembers block).lookup v =
      if v ≠ 0 ∧ v ∈ block then some ((block.zipIdx.filter (·.1 == v)).map (·.2)) else none := by
  cases h : (blockMembers block).lookup v with
  | none =>
    rw [ite_eq_right]
    intro existsKey
    have hm : (v, positions block v) ∈ blockMembers block := member.mpr ⟨existsKey, rfl⟩
    exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp h _ hm)) rfl
  | some ps =>
    obtain ⟨_, _, split, _⟩ := List.lookup_eq_some_iff.mp h
    have hm : (v, ps) ∈ blockMembers block := by simp [split]
    obtain ⟨existsKey, rfl⟩ := member.mp hm
    rw [ite_eq_left existsKey]
    rfl

/-- A position occurs once under its own nonzero word and zero times under any other word.
An index outside the block, or one holding zero, occurs nowhere. -/
theorem blockMembers_count (block : List UInt64) (v : UInt64) (i : Nat) :
    (((blockMembers block).lookup v).getD []).count i =
      if v ≠ 0 ∧ block[i]? = some v then 1 else 0 := by
  rw [blockMembers_lookup]
  split
  next h =>
    have nd : (positions block v).Nodup := (ascending block v).imp Nat.ne_of_lt
    change (positions block v).count i = _
    rw [nd.count]
    simp [h.1, mem_positions]
  next h =>
    rw [ite_eq_right (fun p => h ⟨p.1, List.mem_of_getElem? p.2⟩)]
    rfl

/-- Appending a word to a block appends the old block length to that word's group if the
word is nonzero, creating the group when needed. All other lookups are unchanged. -/
theorem blockMembers_push (block : List UInt64) (v w : UInt64) :
    (blockMembers (block ++ [w])).lookup v =
      if w ≠ 0 ∧ w = v then some (((blockMembers block).lookup v).getD [] ++ [block.length])
      else (blockMembers block).lookup v := by
  rw [blockMembers_lookup, blockMembers_lookup, List.zipIdx_append, List.filter_append, List.map_append]
  by_cases hw : w = v
  · subst w
    by_cases hz : v = 0
    · simp [hz]
    by_cases hv : v ∈ block
    · simp [hz, hv]
    have hempty : positions block v = [] := by
      exact List.eq_nil_iff_forall_not_mem.mpr fun _ h => hv (List.mem_of_getElem? (mem_positions.mp h))
    unfold positions at hempty
    simp [hz, hv, hempty]
  · simp [hw, Ne.symm hw]

end Rattle

/-- info: 'Rattle.blockMembers_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockMembers_distinct

/-- info: 'Rattle.blockMembers_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockMembers_group

/-- info: 'Rattle.blockMembers_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockMembers_lookup

/-- info: 'Rattle.blockMembers_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockMembers_count

/-- info: 'Rattle.blockMembers_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockMembers_push
