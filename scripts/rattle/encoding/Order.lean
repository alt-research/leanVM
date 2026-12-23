import BlockMembers

/-!
# Canonical group order

The count sort in `blockMembers` preserves the initial unsigned key order inside each tie.
These two criteria determine a unique permutation of the groups.
-/

namespace Rattle
open NativeVm.Model List

private abbrev Group := UInt64 × List Nat
private def byCount (a b : Group) : Bool := a.2.length ≤ b.2.length

private theorem countTrans (a b c : Group) :
    byCount a b → byCount b c → byCount a c := by
  simp only [byCount, decide_eq_true_eq]
  exact Nat.le_trans

private theorem countTotal (a b : Group) : byCount a b || byCount b a := by
  simpa only [byCount, Bool.or_eq_true, decide_eq_true_eq] using Nat.le_total a.2.length b.2.length

-- All groups of one count already form a sorted sublist. Stability keeps that
-- sublist in the result, and preservation of length rules out extra entries.
private theorem ties (ms : List Group) (n : Nat) :
    (ms.mergeSort byCount).filter (fun a => a.2.length == n) =
    ms.filter (fun a => a.2.length == n) := by
  let p := fun a : Group => a.2.length == n
  have hs : (ms.filter p).Pairwise (fun a b => byCount a b) := by
    apply pairwise_of_forall_sublist
    intro a b h
    have ha := (mem_filter.mp (h.subset (show a ∈ [a,b] by simp))).2
    have hb := (mem_filter.mp (h.subset (show b ∈ [a,b] by simp))).2
    simp only [p, beq_iff_eq] at ha hb
    simp [byCount, ha, hb]
  have sub := sublist_mergeSort countTrans countTotal hs (filter_sublist (p := p) (l := ms))
  have same : (ms.filter p).filter p = ms.filter p :=
    filter_eq_self.mpr fun _ hm => (mem_filter.mp hm).2
  have h := sub.filter p
  rw [same] at h
  exact (h.eq_of_length ((mergeSort_perm ms byCount).filter p).length_eq.symm).symm

/-- Counts increase weakly. For tied counts the smaller unsigned word comes first. -/
theorem blockMembers_order (block : List UInt64) :
    (blockMembers block).Pairwise (fun a b =>
      a.2.length < b.2.length ∨ (a.2.length = b.2.length ∧ a.1 < b.1)) := by
  let keys := ((block.filter (· != 0)).eraseDups).mergeSort (· ≤ ·)
  let ms := keys.map fun v => (v, (block.zipIdx.filter (·.1 == v)).map (·.2))
  have sorted : ms.Pairwise (fun a b => a.1 ≤ b.1) := by
    apply pairwise_map.mpr
    have h : keys.Pairwise (fun a b => a ≤ b) := by
      simpa only [decide_eq_true_eq] using
        (pairwise_mergeSort (le := fun a b : UInt64 => a ≤ b)
          (by simp only [decide_eq_true_eq]; exact fun _ _ _ => UInt64.le_trans)
          (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact UInt64.le_total)
          (block.filter (· != 0)).eraseDups)
    exact h
  have nodup := pairwise_map.mp (blockMembers_distinct block)
  apply pairwise_of_forall_sublist
  intro a b sub
  have le := (pairwise_mergeSort countTrans countTotal ms).forall_sublist sub
  simp only [byCount, decide_eq_true_eq] at le
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact .inl lt
  · have kept := sub.filter (fun m => m.2.length == b.2.length)
    change _ <+ (ms.mergeSort byCount).filter _ at kept
    rw [ties] at kept
    simp only [List.filter_cons, eq, beq_self_eq_true, ite_true, List.filter_nil] at kept
    exact .inr ⟨eq, UInt64.lt_of_le_of_ne ((sorted.filter _).forall_sublist kept)
      (nodup.forall_sublist sub)⟩

/-- A permutation of the same groups that satisfies the count and tie rules
must have exactly the order of the official model. -/
theorem blockMembers_unique (block : List UInt64) (groups : List (UInt64 × List Nat))
    (same : groups.Perm (blockMembers block))
    (ordered : groups.Pairwise (fun a b =>
      a.2.length < b.2.length ∨ (a.2.length = b.2.length ∧ a.1 < b.1))) :
    groups = blockMembers block := by
  refine same.eq_of_pairwise ?_ ordered (blockMembers_order block)
  intro a b _ _ ab ba
  rcases ab with lt | ⟨eq, lt⟩ <;> rcases ba with gt | ⟨eq', gt⟩
  · exact False.elim (Nat.lt_asymm lt gt)
  · omega
  · omega
  · exact False.elim (UInt64.lt_asymm lt gt)

end Rattle

/-- info: 'Rattle.blockMembers_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockMembers_order

/-- info: 'Rattle.blockMembers_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.blockMembers_unique
