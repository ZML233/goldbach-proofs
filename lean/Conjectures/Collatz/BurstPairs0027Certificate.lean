-- Independently formalized kernel-checked finite burst-pair certificate
-- inspired by the mod-4 burst indicator of Chang (arXiv:2603.25753).

namespace Conjectures.Collatz

private def myRange (off : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => myRange off k ++ [off + k]

private theorem myRange_zero_eq_range (n : Nat) : myRange 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ]
    simp [myRange, ih]

private theorem myRange_add (off a b : Nat) :
    myRange off (a + b) = myRange off a ++ myRange (off + a) b := by
  induction b with
  | zero => simp [myRange]
  | succ k ih =>
    rw [Nat.add_succ]
    simp [myRange, ih, List.append_assoc, Nat.add_assoc]

private theorem mem_myRange (off k i : Nat) :
    i ∈ myRange off k ↔ off ≤ i ∧ i < off + k := by
  induction k with
  | zero =>
    simp [myRange]
  | succ k ih =>
    simp [myRange, ih]
    omega

private def bpHalf (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else x

private def bpS (n : Nat) : Nat :=
  Nat.rec (3 * n + 1) (fun _ x => bpHalf x) 24

private def strip2 : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => if x % 2 = 0 then strip2 k (x / 2) else x

private theorem rec_step_bp (k x : Nat) :
    Nat.rec (bpHalf x) (fun _ y => bpHalf y) k = bpHalf (Nat.rec x (fun _ y => bpHalf y) k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg bpHalf ih

private theorem rec_fix_bp {x : Nat} (hx : bpHalf x = x) (k : Nat) :
    Nat.rec x (fun _ y => bpHalf y) k = x := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [ih] using hx

private theorem rec_eq_strip2 (k x : Nat) :
    Nat.rec x (fun _ y => bpHalf y) k = strip2 k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases h : x % 2 = 0
    · change bpHalf (Nat.rec x (fun _ y => bpHalf y) k) = strip2 (k + 1) x
      rw [← rec_step_bp k x]
      have hbp : bpHalf x = x / 2 := by simp [bpHalf, h]
      rw [hbp]
      simp only [strip2, h, ↓reduceIte]
      exact ih (x / 2)
    · have hfix : bpHalf x = x := by simp [bpHalf, h]
      rw [rec_fix_bp hfix (k + 1)]
      simp [strip2, h]

private theorem bpS_eq (n : Nat) : bpS n = strip2 24 (3 * n + 1) :=
  rec_eq_strip2 24 (3 * n + 1)

private def bpLeaf (n : Nat) : Bool × Nat × Nat × Nat × Nat :=
  let s := strip2 24 (3 * n + 1)
  let b1 := n % 4 == 1
  let b2 := s % 4 == 1
  (decide (s % 2 = 1),
   if b1 && b2 then 1 else 0,
   if b1 && !b2 then 1 else 0,
   if !b1 && b2 then 1 else 0,
   if !b1 && !b2 then 1 else 0)

private def bpMerge (a b : Bool × Nat × Nat × Nat × Nat) : Bool × Nat × Nat × Nat × Nat :=
  (a.1 && b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def bpTree (start : Nat) : Nat → Nat → Bool × Nat × Nat × Nat × Nat
  | 0, off => bpLeaf (start + 2 * off)
  | d + 1, off => bpMerge (bpTree start d off) (bpTree start d (off + 2 ^ d))

private theorem bpTree_spec (start d off : Nat) :
    let r := bpTree start d off
    let xs := (myRange off (2 ^ d)).map (fun i => start + 2 * i)
    (r.1 = true → ∀ n, n ∈ xs → bpS n % 2 = 1) ∧
    (xs.filter (fun n => ((n % 4 == 1) == true) && ((bpS n % 4 == 1) == true))).length = r.2.1 ∧
    (xs.filter (fun n => ((n % 4 == 1) == true) && ((bpS n % 4 == 1) == false))).length = r.2.2.1 ∧
    (xs.filter (fun n => ((n % 4 == 1) == false) && ((bpS n % 4 == 1) == true))).length = r.2.2.2.1 ∧
    (xs.filter (fun n => ((n % 4 == 1) == false) && ((bpS n % 4 == 1) == false))).length = r.2.2.2.2 := by
  induction d generalizing off with
  | zero =>
    dsimp only [bpTree, bpLeaf, myRange, Nat.pow_zero, List.nil_append, List.map, List.filter,
      Nat.add_zero]
    simp only [bpS_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h n hn
      simp at hn
      subst hn
      exact of_decide_eq_true h
    · cases ((start + 2 * off) % 4 == 1) <;> cases ((strip2 24 (3 * (start + 2 * off) + 1)) % 4 == 1) <;> rfl
    · cases ((start + 2 * off) % 4 == 1) <;> cases ((strip2 24 (3 * (start + 2 * off) + 1)) % 4 == 1) <;> rfl
    · cases ((start + 2 * off) % 4 == 1) <;> cases ((strip2 24 (3 * (start + 2 * off) + 1)) % 4 == 1) <;> rfl
    · cases ((start + 2 * off) % 4 == 1) <;> cases ((strip2 24 (3 * (start + 2 * off) + 1)) % 4 == 1) <;> rfl
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_two]
    dsimp only [bpTree, bpMerge]
    rw [hpow, myRange_add, List.map_append]
    have hL := ih off
    have hR := ih (off + 2 ^ d)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h n hn
      rw [Bool.and_eq_true] at h
      rw [List.mem_append] at hn
      cases hn with
      | inl h1 => exact hL.1 h.1 n h1
      | inr h2 => exact hR.1 h.2 n h2
    · rw [List.filter_append, List.length_append, hL.2.1, hR.2.1]
    · rw [List.filter_append, List.length_append, hL.2.2.1, hR.2.2.1]
    · rw [List.filter_append, List.length_append, hL.2.2.2.1, hR.2.2.2.1]
    · rw [List.filter_append, List.length_append, hL.2.2.2.2, hR.2.2.2.2]

set_option maxHeartbeats 4000000 in
theorem BurstPairs0027Certificate :
by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 221185+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧ c true true = 1023 ∧ c true false = 1025 ∧ c false true = 1024 ∧ c false false = 1024 := by
  dsimp only
  have hc0 : bpTree 221185 9 0 = (true, 129, 127, 128, 128) := by decide +kernel
  have hc1 : bpTree 221185 9 512 = (true, 127, 129, 128, 128) := by decide +kernel
  have hc2 : bpTree 221185 9 1024 = (true, 128, 128, 128, 128) := by decide +kernel
  have hc3 : bpTree 221185 9 1536 = (true, 128, 128, 128, 128) := by decide +kernel
  have hc4 : bpTree 221185 9 2048 = (true, 129, 127, 128, 128) := by decide +kernel
  have hc5 : bpTree 221185 9 2560 = (true, 127, 129, 128, 128) := by decide +kernel
  have hc6 : bpTree 221185 9 3072 = (true, 128, 128, 128, 128) := by decide +kernel
  have hc7 : bpTree 221185 9 3584 = (true, 127, 129, 128, 128) := by decide +kernel
  have h10_0 : bpTree 221185 10 0 = bpMerge (bpTree 221185 9 0) (bpTree 221185 9 512) := rfl
  have h10_1 : bpTree 221185 10 1024 = bpMerge (bpTree 221185 9 1024) (bpTree 221185 9 1536) := rfl
  have h10_2 : bpTree 221185 10 2048 = bpMerge (bpTree 221185 9 2048) (bpTree 221185 9 2560) := rfl
  have h10_3 : bpTree 221185 10 3072 = bpMerge (bpTree 221185 9 3072) (bpTree 221185 9 3584) := rfl
  have h11_0 : bpTree 221185 11 0 = bpMerge (bpTree 221185 10 0) (bpTree 221185 10 1024) := rfl
  have h11_1 : bpTree 221185 11 2048 = bpMerge (bpTree 221185 10 2048) (bpTree 221185 10 3072) := rfl
  have h12 : bpTree 221185 12 0 = (true, 1023, 1025, 1024, 1024) := by
    change bpMerge (bpTree 221185 11 0) (bpTree 221185 11 2048) = _
    rw [h11_0, h11_1, h10_0, h10_1, h10_2, h10_3, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    rfl
  have hspec := bpTree_spec 221185 12 0
  rw [h12] at hspec
  have hrg : List.range 4096 = myRange 0 (2 ^ 12) := (myRange_zero_eq_range 4096).symm
  rw [hrg]
  exact ⟨hspec.1 rfl, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

end Conjectures.Collatz
