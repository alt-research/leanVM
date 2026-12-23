import Padding

/-!
# From the hosted word interface to the official five-word header

The state transition below specifies the full and partial block interfaces of
`keccak256_words`. It uses one common state function without inspecting its internals.
The capacity lanes must stay unchanged during a rate update. The Rust checks for
the two iterator bodies supply only the first 17 lanes.
-/

namespace Rattle

open NativeVm.Model LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- XOR the 17 rate lanes with the current block. On the final block apply the
two masks from the program padding contract. Copy the other eight lanes. -/
def rateUpdate (ws : List UInt64) (n block : Nat) (last : Bool) (s : KeccakState) : KeccakState :=
  Vector.ofFn fun i =>
    if i.val < 17 then
      let lane := Keccak.lane s i.val ^^^ ws.getD (17 * block + i.val) 0
      if last then
        lane ^^^ (if i.val = (n + 1) % 17 then (0x100 : UInt64) else 0) ^^^
          (if i.val = 16 then (0x8000000000000000 : UInt64) else 0)
      else lane
    else Keccak.lane s i.val

/-- Read the full blocks in order and always finish with the padded tail. -/
def wordRun (π : KeccakState → KeccakState) (ws : List UInt64) (n : Nat) :
    Nat → Nat → KeccakState → KeccakState
  | 0, b, s => π (rateUpdate ws n b true s)
  | left + 1, b, s => wordRun π ws n left (b + 1) (π (rateUpdate ws n b false s))

private theorem run_eq (π : KeccakState → KeccakState) (xs : List UInt64) (word : Nat → UInt64)
    (h : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k)
    (left b : Nat) (s : KeccakState) (remaining : b + left = (9 + 8 * xs.length) / 136) :
    wordRun π ((List.range (xs.length + 2)).map word) xs.length left b s =
      absorbWith (m := Id) π left s ((message xs).drop (136 * b)) := by
  induction left generalizing b s with
  | zero =>
    simp only [Nat.add_zero] at remaining
    subst b
    rw [wordRun, absorbWith, absorbBlockWith]
    apply congrArg π
    unfold rateUpdate
    apply congrArg Vector.ofFn
    funext i
    split
    next hi =>
      rw [final_lane _ _ h _ hi]
      simp only [ite_true, UInt64.xor_assoc]
    · rfl
  | succ left ih =>
    rw [wordRun, absorbWith, ih _ _ (by omega)]
    simp only [rate, List.drop_drop, Nat.mul_add, Nat.mul_one]
    apply congrArg (fun t => absorbWith (m := Id) π left t ((message xs).drop (136 * b + 136)))
    unfold absorbBlockWith rateUpdate
    apply congrArg π
    apply congrArg Vector.ofFn
    funext i
    split
    next hi =>
      rw [full_lane _ _ h _ _ hi]
      rfl
    · rfl

/-- The word interface returns the first four lanes of the final state in order. -/
def digestWords (π : KeccakState → KeccakState) (ws : List UInt64) (n : Nat) : Digest256 :=
  let s := wordRun π ws n ((9 + 8 * n) / 136) 0 (Vector.replicate 25 0)
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

/-- For any shared state function, the word interface over the A01 callback and
the specification over the tagged message give the same digest. -/
theorem digestWords_eq (π : KeccakState → KeccakState) (xs : List UInt64) (word : Nat → UInt64)
    (h : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k) :
    digestWords π ((List.range (xs.length + 2)).map word) xs.length =
      keccak256With (m := Id) π (message xs) := by
  unfold digestWords keccak256With
  rw [message_length, run_eq π xs word h _ _ _ (by omega), Nat.mul_zero, List.drop_zero]
  rfl

/-- The x86-64 caller guard is exact for the byte length. Both the word count
and the fifth header word also fit at this bound. -/
theorem request_bounds (n : Nat) :
    (9 + 8 * n < 2^64 ↔ n ≤ 2^61 - 2) ∧
    (9 + 8 * n < 2^64 → n + 2 < 2^64 ∧ n.toUInt64.toNat = n ∧ 8 * (n + 2) = (9 + 8 * n) + 7) := by
  refine ⟨by omega, fun h => ⟨by omega, ?_, by omega⟩⟩
  exact Nat.mod_eq_of_lt (show n < 2^64 by omega)

/-- Match the two Rust interface contracts to the official model. The callback
satisfies the word equation, the digest satisfies the word-run contract, and
the caller keeps the four returned words followed by the bytecode length.
The header agrees with the model even if any body is appended. -/
theorem prepared_header (xs : List UInt64) (word : Nat → UInt64)
    (reply : Digest256) (header body : List UInt64)
    (fits : 9 + 8 * xs.length < 2^64)
    (contents : ∀ k, k < xs.length + 2 → (word k).toNat = ivWord (xs.map UInt64.toNat) k)
    (hash : reply = digestWords keccakF1600 ((List.range (xs.length + 2)).map word) xs.length)
    (written : header.map UInt64.toNat = reply.toList.map UInt64.toNat ++ [xs.length]) :
    header = (keccak256 (message xs)).toList ++ [xs.length.toUInt64] ∧
    header.length = 5 ∧
    (header ++ body).take programHeader = (prepare xs).take programHeader ∧
    (header ++ body).drop programHeader = body := by
  have digest : reply = keccak256 (message xs) := hash.trans (digestWords_eq _ _ _ contents)
  have count := ((request_bounds xs.length).2 fits).2.1
  have eq : header = reply.toList ++ [xs.length.toUInt64] := by
    apply (List.map_inj_right (fun _ _ => UInt64.toNat_inj.mp)).mp
    rw [written, List.map_append, List.map_cons, List.map_nil, count]
  have size : header.length = programHeader := by simp [eq, programHeader]
  refine ⟨by rw [eq, digest], size, ?_, ?_⟩
  · rw [List.take_left' size, eq, digest, prepare, fiatShamirIv_message]
    change _ = List.take (4 + 1) _
    rw [List.take_add, List.take_left' Vector.length_toList,
        List.drop_left' Vector.length_toList]
    rfl
  · rw [← size, List.drop_left]

-- Instantiate every premise with the model callback, the word-run implementation
-- and a concrete construction of the header, for any bytecode in the domain.
example (xs body : List UInt64) (fits : 9 + 8 * xs.length < 2^64) :
    let word := fun k => (ivWords xs.toArray).getD k 0
    let reply := digestWords keccakF1600 ((List.range (xs.length + 2)).map word) xs.length
    let header := reply.toList ++ [xs.length.toUInt64]
    (header ++ body).take programHeader = (prepare xs).take programHeader := by
  intro word reply header
  have contents (k : Nat) (hk : k < xs.length + 2) :
      (word k).toNat = ivWord (xs.map UInt64.toNat) k := by
    have hi : k < (ivWords xs.toArray).size := by simpa [ivWords_size] using hk
    simp only [word, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
      Option.getD_some, ivWords_entry]
  have written : header.map UInt64.toNat = reply.toList.map UInt64.toNat ++ [xs.length] := by
    unfold header
    rw [List.map_append, List.map_cons, List.map_nil, ((request_bounds _).2 fits).2.1]
  exact (prepared_header xs word reply header body fits contents rfl written).2.2.1

end Rattle

/-- info: 'Rattle.digestWords_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.digestWords_eq

/-- info: 'Rattle.request_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.request_bounds

/-- info: 'Rattle.prepared_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rattle.prepared_header
