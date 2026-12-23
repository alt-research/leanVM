import Encoding
import Header

/-!
# From the checked preparation loop to the official output

`History` follows the two constructors of the AnTT postcondition. At each step the
grouping contract is for the next slice, and the writer keeps the previous output.
The invariant completes the unread suffix using the official block encoder.
-/

namespace Rattle.Composition

open NativeVm.Model LeanVM.Semantics LeanVM.Protocol

abbrev Group := UInt64 × List Nat

-- The recursion in the AnTT lookup_indices theorem, with keys represented as words.
private def indices : List UInt64 → Nat → UInt64 → List Nat
  | [], _, _ => []
  | x :: xs, i, q =>
    let rest := indices xs (i + 1) q
    if q ≠ 0 ∧ q = x then i :: rest else rest

private theorem indices_eq (xs : List UInt64) (i : Nat) (q : UInt64) :
    indices xs i q =
      if q = 0 then [] else ((xs.zipIdx i).filter (·.1 == q)).map Prod.snd := by
  induction xs generalizing i with
  | nil => simp [indices]
  | cons x xs ih =>
    by_cases hz : q = 0
    · subst q
      simp [indices, ih]
    by_cases he : q = x
    · simp [indices, ih, hz, ← he, List.zipIdx_cons]
    · simp [indices, ih, hz, he, List.zipIdx_cons, beq_eq_false_iff_ne.mpr (Ne.symm he)]

private def present : List Nat → Option (List Nat)
  | [] => none
  | i :: is => some (i :: is)

private theorem lookup_spec (xs : List UInt64) (q : UInt64) :
    present (indices xs 0 q) = (blockMembers xs).lookup q := by
  rw [indices_eq, blockMembers_lookup]
  by_cases hz : q = 0
  · simp [hz, present]
  rw [ite_eq_right hz]
  have empty : ((xs.zipIdx.filter (·.1 == q)).map Prod.snd = []) ↔ q ∉ xs := by
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    constructor
    · intro notKey mem
      have h : q ∈ xs.zipIdx.map Prod.fst := by simpa using mem
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact notKey e he (by simp)
    · intro absent e he eq
      apply absent
      rw [← List.zipIdx_map_fst 0 xs]
      exact List.mem_map.mpr ⟨e, he, beq_iff_eq.mp eq⟩
  by_cases h : q ∈ xs
  · rw [ite_eq_left ⟨hz, h⟩]
    have ne := mt empty.mp (fun absent => absent h)
    cases eq : (xs.zipIdx.filter (·.1 == q)).map Prod.snd with
    | nil => exact (ne eq).elim
    | cons => rfl
  · rw [ite_eq_right (fun p => h p.2), empty.mpr h]
    rfl

/-- The map is in strictly increasing unsigned key order. The lookup of a key
gives the positions of the matching nonzero word, or no entry when there are none. -/
def Grouped (xs : List UInt64) (input : List Group) : Prop :=
  input.Pairwise (fun a b => a.1.toNat < b.1.toNat) ∧
  ∀ q, input.lookup q = present (indices xs 0 q)

/-- The AnTT writer contract keeps the prior words and appends the count and the
canonical permutation's rows. The order compares unsigned keys on equal counts. -/
def Encoded (input : List Group) (prior next : List UInt64) : Prop :=
  ∃ groups : List Group, input.Perm groups ∧ groups.length = input.length ∧
    groups.Pairwise (fun a b => a.2.length ≤ b.2.length ∧
      (a.2.length = b.2.length → a.1.toNat < b.1.toNat)) ∧
    next.map UInt64.toNat = prior.map UInt64.toNat ++ (groups.length :: streamRows groups)

private theorem append_eq {xs prior next : List UInt64} {input : List Group}
    (size : xs.length ≤ 2 ^ blockLog) (grouped : Grouped xs input)
    (encoded : Encoded input prior next) :
    next = prior ++ blockWords xs := by
  obtain ⟨keys, lookup⟩ := grouped
  obtain ⟨gs, perm, _, ordered, written⟩ := encoded
  have distinct : (input.map Prod.fst).Nodup := by
    apply List.pairwise_map.mpr
    exact keys.imp fun h => UInt64.ne_of_lt (UInt64.lt_iff_toNat_lt.mpr h)
  have le : gs.Pairwise (fun a b =>
      a.2.length < b.2.length ∨ (a.2.length = b.2.length ∧ a.1 < b.1)) := by
    apply ordered.imp
    rintro a b ⟨ab, tie⟩
    rcases Nat.lt_or_eq_of_le ab with lt | eq
    · exact .inl lt
    · exact .inr ⟨eq, UInt64.lt_iff_toNat_lt.mpr (tie eq)⟩
  have output : (next.drop prior.length).map UInt64.toNat = gs.length :: streamRows gs := by
    rw [List.map_drop, written, List.drop_left' (by simp)]
  have block := (canonical_stream xs _ [] input gs size distinct
    (fun q => by rw [lookup, lookup_spec, blockMembers_lookup]) perm le output).1
  have first : next.take prior.length = prior := by
    apply (List.map_inj_right (fun _ _ => UInt64.toNat_inj.mp)).mp
    rw [List.map_take, written, List.take_left' (by simp)]
  rw [← List.take_append_drop prior.length next, first, block]

/-- Each transition consumes one nonempty initial chunk. The indices are the
unread input and the accumulated words, as in the AnTT History relation. -/
inductive History (xs : List UInt64) (reply : Digest256) : List UInt64 → List UInt64 → Prop where
  | start (header : List UInt64)
      (written : header.map UInt64.toNat = reply.toList.map UInt64.toNat ++ [xs.length]) :
      History xs reply xs header
  | append (rest prior next : List UInt64) (input : List Group)
      (past : History xs reply rest prior) (positive : 0 < rest.length)
      (grouped : Grouped (rest.take 8192) input) (encoded : Encoded input prior next) :
      History xs reply (rest.drop 8192) next

private def body (xs : List UInt64) :=
  (chunksOf (2 ^ blockLog) xs).flatMap blockWords

private theorem body_step (rest : List UInt64) (positive : 0 < rest.length) :
    body rest = blockWords (rest.take 8192) ++ body (rest.drop 8192) := by
  have ne : rest ≠ [] := List.length_pos_iff.mp positive
  unfold body
  rw [chunksOf, dite_eq_right (by simp [ne]), List.flatMap_cons]
  rfl

/-- Completing the unread suffix always yields the original program's stream.
The hash premise is the word interface from the prepared header theorem. -/
theorem complete (xs rest out : List UInt64) (word : Nat → UInt64) (reply : Digest256)
    (fits : 9 + 8 * xs.length < 2^64)
    (contents : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k)
    (hash : reply = digestWords keccakF1600 ((List.range (xs.length + 2)).map word) xs.length)
    (path : History xs reply rest out) :
    out ++ body rest = prepare xs := by
  induction path with
  | start header written =>
    obtain ⟨eq, _, _, _⟩ := prepared_header xs word reply header (body xs) fits contents hash written
    rw [eq, List.append_assoc, prepare, fiatShamirIv_message]
    rfl
  | append tail prior next input _ pos grouped encoded ih =>
    have size : (tail.take 8192).length ≤ 2 ^ blockLog := List.length_take_le 8192 tail
    rw [append_eq size grouped encoded, List.append_assoc, ← body_step tail pos, ih]

/-- An exhausted traversal returns all and only the official prepared words.
The model reader recovers every group with no trailing data after the last block. -/
theorem prepare_eq (xs out : List UInt64) (word : Nat → UInt64) (reply : Digest256)
    (fits : 9 + 8 * xs.length < 2^64)
    (contents : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k)
    (hash : reply = digestWords keccakF1600 ((List.range (xs.length + 2)).map word) xs.length)
    (path : History xs reply [] out) :
    out = prepare xs ∧ decodeBlocks xs.length (out.drop programHeader) =
      some ((chunksOf (2 ^ blockLog) xs).map blockMembers, []) := by
  have eq := complete xs [] out word reply fits contents hash path
  have empty : body [] = [] := by simp [body, chunksOf]
  rw [empty, List.append_nil] at eq
  exact ⟨eq, eq.symm ▸ decodeBlocks_prepare xs⟩

-- A nonempty instance exercises the start, a short last block, a repeated
-- value, a tied count, a permutation, and a position at index zero.
example :
    let xs : List UInt64 := [5, 7, 5, 9]
    let word := fun k => (ivWords xs.toArray).getD k 0
    let reply := digestWords keccakF1600 ((List.range (xs.length + 2)).map word) xs.length
    let header := reply.toList ++ [xs.length.toUInt64]
    let out := header ++ [3, 7, 1, 1, 9, 1, 3, 5, 2, 0x20000]
    History xs reply [] out ∧ out = prepare xs := by
  intro xs word reply header out
  let input : List Group := [(5, [0, 2]), (7, [1]), (9, [3])]
  let sorted : List Group := [(7, [1]), (9, [3]), (5, [0, 2])]
  have start : History xs reply xs header := by
    apply History.start
    simp [header, xs]
  have grouped : Grouped (xs.take 8192) input := by
    refine ⟨by decide +kernel, ?_⟩
    intro q
    by_cases h5 : q = 5
    · subst q
      decide +kernel
    by_cases h7 : q = 7
    · subst q
      decide +kernel
    by_cases h9 : q = 9
    · subst q
      decide +kernel
    simp [xs, input, List.lookup_cons, indices, h5, h7, h9,
      beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h7, beq_eq_false_iff_ne.mpr h9, present]
  have output : Encoded input header out := by
    refine ⟨sorted, ?_, rfl, by decide +kernel, ?_⟩
    · exact (List.perm_middle (a := (5, [0, 2])) (l₁ := [(7, [1]), (9, [3])]) (l₂ := [])).symm
    · unfold out
      rw [List.map_append]
      congr 1
      decide +kernel
  have path : History xs reply [] out :=
    History.append xs header out input start (by decide +kernel) grouped output
  have words (k : Nat) (hk : k < xs.length + 2) :
      (word k).toNat = ivWord (xs.map UInt64.toNat) k := by
    have hi : k < (ivWords xs.toArray).size := by simpa [ivWords_size] using hk
    simp only [word, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Option.getD_some, ivWords_entry]
  exact ⟨path, (prepare_eq xs out word reply (by decide +kernel) words rfl path).1⟩

end Rattle.Composition

/-- info: 'Rattle.Composition.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.Composition.complete

/-- info: 'Rattle.Composition.prepare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.Composition.prepare_eq
