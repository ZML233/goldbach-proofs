-- Independent kernel-verified finite certificate for L-collatz-burst-pairs-0021-certificate.

namespace CollatzBurst_0021certificate

def stripRec (k x : Nat) : Nat :=
  Nat.rec x (fun _ y => if y % 2 = 0 then y / 2 else y) k

def stripFast : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => if x % 2 = 0 then stripFast k (x / 2) else x

private theorem stripRec_odd (k x : Nat) (h : x % 2 ≠ 0) : stripRec k x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (if stripRec k x % 2 = 0 then stripRec k x / 2 else stripRec k x) = x
      rw [ih]
      simp [h]

private theorem stripRec_step (k x : Nat) :
    stripRec k (if x % 2 = 0 then x / 2 else x) =
      (if stripRec k x % 2 = 0 then stripRec k x / 2 else stripRec k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      exact congrArg (fun y => if y % 2 = 0 then y / 2 else y) ih

theorem stripRec_eq_stripFast (k x : Nat) : stripRec k x = stripFast k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      change (if stripRec k x % 2 = 0 then stripRec k x / 2 else stripRec k x) = _
      rw [← stripRec_step]
      unfold stripFast
      by_cases h : x % 2 = 0
      · simp only [h, ↓reduceIte]
        exact ih (x / 2)
      · simp only [h, ↓reduceIte]
        exact stripRec_odd k x h

def segRange (off : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => segRange off k ++ [off + k]

theorem segRange_zero (n : Nat) : segRange 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ]
      simp [segRange, ih]

theorem segRange_add (off a b : Nat) :
    segRange off (a + b) = segRange off a ++ segRange (off + a) b := by
  induction b with
  | zero => simp [segRange]
  | succ k ih =>
      rw [Nat.add_succ]
      simp [segRange, ih, List.append_assoc, Nat.add_assoc]

structure Quad where
  ok : Bool
  tt : Nat
  tf : Nat
  ft : Nat
  ff : Nat
  deriving DecidableEq

def mergeQ (x y : Quad) : Quad :=
  ⟨x.ok && y.ok, x.tt + y.tt, x.tf + y.tf, x.ft + y.ft, x.ff + y.ff⟩

def leafQ (fuel base i : Nat) : Quad :=
  let n := base + 2 * i
  let s := stripFast fuel (3 * n + 1)
  let bn := n % 4 == 1
  let bs := s % 4 == 1
  ⟨decide (s % 2 = 1),
   if bn && bs then 1 else 0,
   if bn && !bs then 1 else 0,
   if !bn && bs then 1 else 0,
   if !bn && !bs then 1 else 0⟩

def treeQ (fuel base : Nat) : Nat → Nat → Quad
  | 0, off => leafQ fuel base off
  | d + 1, off => mergeQ (treeQ fuel base d off) (treeQ fuel base d (off + 2 ^ d))

theorem treeQ_spec (fuel base d off : Nat) :
    let q := treeQ fuel base d off
    let xs := (segRange off (2 ^ d)).map (fun i => base + 2 * i)
    let S := fun n : Nat => stripFast fuel (3 * n + 1)
    let B := fun n : Nat => n % 4 == 1
    let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length
    (q.ok = true → ∀ n, n ∈ xs → S n % 2 = 1) ∧
    c true true = q.tt ∧ c true false = q.tf ∧
    c false true = q.ft ∧ c false false = q.ff := by
  induction d generalizing off with
  | zero =>
      dsimp only [treeQ, leafQ, segRange, Nat.pow_zero, List.nil_append, Nat.add_zero, List.map]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h n hn
        simp at hn
        subst hn
        exact of_decide_eq_true h
      · dsimp only [List.filter]
        cases ((base + 2 * off) % 4 == 1) <;> cases (stripFast fuel (3 * (base + 2 * off) + 1) % 4 == 1) <;> rfl
      · dsimp only [List.filter]
        cases ((base + 2 * off) % 4 == 1) <;> cases (stripFast fuel (3 * (base + 2 * off) + 1) % 4 == 1) <;> rfl
      · dsimp only [List.filter]
        cases ((base + 2 * off) % 4 == 1) <;> cases (stripFast fuel (3 * (base + 2 * off) + 1) % 4 == 1) <;> rfl
      · dsimp only [List.filter]
        cases ((base + 2 * off) % 4 == 1) <;> cases (stripFast fuel (3 * (base + 2 * off) + 1) % 4 == 1) <;> rfl
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      dsimp only [treeQ, mergeQ]
      rw [hpow, segRange_add, List.map_append]
      have hL := ih off
      have hR := ih (off + 2 ^ d)
      dsimp only at hL hR ⊢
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

theorem certify (fuel base d tt tf ft ff : Nat)
    (htree : treeQ fuel base d 0 = ⟨true, tt, tf, ft, ff⟩) :
    let S := fun n : Nat => stripRec fuel (3 * n + 1)
    let xs := (List.range (2 ^ d)).map (fun i => base + 2 * i)
    let B := fun n : Nat => n % 4 == 1
    let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length
    (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧
      c true true = tt ∧ c true false = tf ∧ c false true = ft ∧ c false false = ff := by
  have hspec := treeQ_spec fuel base d 0
  rw [htree, segRange_zero] at hspec
  dsimp only at hspec ⊢
  simp only [stripRec_eq_stripFast]
  exact ⟨hspec.1 rfl, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

end CollatzBurst_0021certificate

set_option maxHeartbeats 4000000 in
theorem Conjectures.Collatz.BurstPairs0021Certificate : (by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 172033+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧ c true true = 1024 ∧ c true false = 1024 ∧ c false true = 1024 ∧ c false false = 1024) :=
  CollatzBurst_0021certificate.certify 24 172033 12 1024 1024 1024 1024 (by decide +kernel)
