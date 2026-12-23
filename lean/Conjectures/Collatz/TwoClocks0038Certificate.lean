-- Independently formalized kernel-checked finite two-clocks certificate
-- inspired by the local two-clock budgets of anotb/collatz-density-local.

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

private def cStep (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if s.1 = 1 then s
  else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

private def cRec (f : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ y => cStep y) f

private theorem cRec_step (f : Nat) (s : Nat × Nat × Nat) :
    cRec f (cStep s) = cStep (cRec f s) := by
  induction f with
  | zero => rfl
  | succ k ih => exact congrArg cStep ih

private theorem cRec_succ (f : Nat) (s : Nat × Nat × Nat) :
    cRec (f + 1) s = cRec f (cStep s) :=
  (cRec_step f s).symm

private theorem cRec_one (f e u : Nat) : cRec f (1, e, u) = (1, e, u) := by
  induction f with
  | zero => rfl
  | succ k ih =>
    change cStep (cRec k (1, e, u)) = (1, e, u)
    rw [ih]
    rfl

private theorem cStep_even (n e u : Nat) (h1 : n ≠ 1) (h2 : n % 2 = 0) :
    cStep (n, e, u) = (n / 2, e + 1, u) := by
  simp [cStep, h1, h2]

private theorem cStep_odd (n e u : Nat) (h1 : n ≠ 1) (h2 : n % 2 ≠ 0) :
    cStep (n, e, u) = ((3 * n + 1) / 2, e + 1, u + 1) := by
  simp [cStep, h1, h2]

private theorem cStep_three (n e u : Nat) (hn : 8 ≤ n) :
    cStep (cStep (cStep (n, e, u))) =
      let q := n / 8
      match n % 8 with
      | 0 => (q, e + 3, u)
      | 1 => (9 * q + 2, e + 3, u + 2)
      | 2 => (3 * q + 1, e + 3, u + 1)
      | 3 => (9 * q + 4, e + 3, u + 2)
      | 4 => (3 * q + 2, e + 3, u + 1)
      | 5 => (3 * q + 2, e + 3, u + 1)
      | 6 => (9 * q + 8, e + 3, u + 2)
      | _ => (27 * q + 26, e + 3, u + 3) := by
  have hdiv : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  have hq : 1 ≤ n / 8 := by omega
  have hr : n % 8 < 8 := Nat.mod_lt n (by omega)
  dsimp only
  generalize n / 8 = q at hdiv hq ⊢
  generalize n % 8 = r at hdiv hr ⊢
  subst hdiv
  match r with
  | 0 =>
    rw [cStep_even (8 * q + 0) e u (by omega) (by omega), show (8 * q + 0) / 2 = 4 * q by omega]
    rw [cStep_even (4 * q) (e + 1) u (by omega) (by omega), show (4 * q) / 2 = 2 * q by omega]
    rw [cStep_even (2 * q) (e + 1 + 1) u (by omega) (by omega), show (2 * q) / 2 = q by omega]; rfl
  | 1 =>
    rw [cStep_odd (8 * q + 1) e u (by omega) (by omega), show (3 * (8 * q + 1) + 1) / 2 = 12 * q + 2 by omega]
    rw [cStep_even (12 * q + 2) (e + 1) (u + 1) (by omega) (by omega), show (12 * q + 2) / 2 = 6 * q + 1 by omega]
    rw [cStep_odd (6 * q + 1) (e + 1 + 1) (u + 1) (by omega) (by omega), show (3 * (6 * q + 1) + 1) / 2 = 9 * q + 2 by omega]; rfl
  | 2 =>
    rw [cStep_even (8 * q + 2) e u (by omega) (by omega), show (8 * q + 2) / 2 = 4 * q + 1 by omega]
    rw [cStep_odd (4 * q + 1) (e + 1) u (by omega) (by omega), show (3 * (4 * q + 1) + 1) / 2 = 6 * q + 2 by omega]
    rw [cStep_even (6 * q + 2) (e + 1 + 1) (u + 1) (by omega) (by omega), show (6 * q + 2) / 2 = 3 * q + 1 by omega]; rfl
  | 3 =>
    rw [cStep_odd (8 * q + 3) e u (by omega) (by omega), show (3 * (8 * q + 3) + 1) / 2 = 12 * q + 5 by omega]
    rw [cStep_odd (12 * q + 5) (e + 1) (u + 1) (by omega) (by omega), show (3 * (12 * q + 5) + 1) / 2 = 18 * q + 8 by omega]
    rw [cStep_even (18 * q + 8) (e + 1 + 1) (u + 1 + 1) (by omega) (by omega), show (18 * q + 8) / 2 = 9 * q + 4 by omega]; rfl
  | 4 =>
    rw [cStep_even (8 * q + 4) e u (by omega) (by omega), show (8 * q + 4) / 2 = 4 * q + 2 by omega]
    rw [cStep_even (4 * q + 2) (e + 1) u (by omega) (by omega), show (4 * q + 2) / 2 = 2 * q + 1 by omega]
    rw [cStep_odd (2 * q + 1) (e + 1 + 1) u (by omega) (by omega), show (3 * (2 * q + 1) + 1) / 2 = 3 * q + 2 by omega]; rfl
  | 5 =>
    rw [cStep_odd (8 * q + 5) e u (by omega) (by omega), show (3 * (8 * q + 5) + 1) / 2 = 12 * q + 8 by omega]
    rw [cStep_even (12 * q + 8) (e + 1) (u + 1) (by omega) (by omega), show (12 * q + 8) / 2 = 6 * q + 4 by omega]
    rw [cStep_even (6 * q + 4) (e + 1 + 1) (u + 1) (by omega) (by omega), show (6 * q + 4) / 2 = 3 * q + 2 by omega]; rfl
  | 6 =>
    rw [cStep_even (8 * q + 6) e u (by omega) (by omega), show (8 * q + 6) / 2 = 4 * q + 3 by omega]
    rw [cStep_odd (4 * q + 3) (e + 1) u (by omega) (by omega), show (3 * (4 * q + 3) + 1) / 2 = 6 * q + 5 by omega]
    rw [cStep_odd (6 * q + 5) (e + 1 + 1) (u + 1) (by omega) (by omega), show (3 * (6 * q + 5) + 1) / 2 = 9 * q + 8 by omega]; rfl
  | 7 =>
    rw [cStep_odd (8 * q + 7) e u (by omega) (by omega), show (3 * (8 * q + 7) + 1) / 2 = 12 * q + 11 by omega]
    rw [cStep_odd (12 * q + 11) (e + 1) (u + 1) (by omega) (by omega), show (3 * (12 * q + 11) + 1) / 2 = 18 * q + 17 by omega]
    rw [cStep_odd (18 * q + 17) (e + 1 + 1) (u + 1 + 1) (by omega) (by omega), show (3 * (18 * q + 17) + 1) / 2 = 27 * q + 26 by omega]; rfl
  | _ + 8 => omega

private def runFast (f n e u : Nat) : Nat × Nat × Nat :=
  match f with
  | 0 => (n, e, u)
  | f + 1 =>
    if n = 1 then (1, e, u)
    else if 8 ≤ n ∧ 2 ≤ f then
      let q := n / 8
      match n % 8 with
      | 0 => runFast (f - 2) q (e + 3) u
      | 1 => runFast (f - 2) (9 * q + 2) (e + 3) (u + 2)
      | 2 => runFast (f - 2) (3 * q + 1) (e + 3) (u + 1)
      | 3 => runFast (f - 2) (9 * q + 4) (e + 3) (u + 2)
      | 4 => runFast (f - 2) (3 * q + 2) (e + 3) (u + 1)
      | 5 => runFast (f - 2) (3 * q + 2) (e + 3) (u + 1)
      | 6 => runFast (f - 2) (9 * q + 8) (e + 3) (u + 2)
      | _ => runFast (f - 2) (27 * q + 26) (e + 3) (u + 3)
    else if n % 2 = 0 then runFast f (n / 2) (e + 1) u
    else runFast f ((3 * n + 1) / 2) (e + 1) (u + 1)
termination_by f

private theorem cRec_eq_runFast (f n e u : Nat) :
    cRec f (n, e, u) = runFast f n e u := by
  cases f with
  | zero =>
    unfold runFast
    rfl
  | succ f =>
    unfold runFast
    by_cases h1 : n = 1
    · subst h1
      simp [cRec_one]
    · simp only [h1, ↓reduceIte]
      by_cases h3 : 8 ≤ n ∧ 2 ≤ f
      · simp only [h3]
        have hf3 : f + 1 = (f - 2) + 3 := by omega
        rw [hf3, cRec_succ, cRec_succ, cRec_succ, cStep_three n e u h3.1]
        cases n % 8 with
        | zero => exact cRec_eq_runFast (f - 2) _ _ _
        | succ r =>
          match r with
          | 0 => exact cRec_eq_runFast (f - 2) _ _ _
          | 1 => exact cRec_eq_runFast (f - 2) _ _ _
          | 2 => exact cRec_eq_runFast (f - 2) _ _ _
          | 3 => exact cRec_eq_runFast (f - 2) _ _ _
          | 4 => exact cRec_eq_runFast (f - 2) _ _ _
          | 5 => exact cRec_eq_runFast (f - 2) _ _ _
          | _ + 6 => exact cRec_eq_runFast (f - 2) _ _ _
      · simp only [h3, ↓reduceIte]
        rw [cRec_succ]
        by_cases h2 : n % 2 = 0
        · simp only [cStep, h1, h2, ↓reduceIte]
          exact cRec_eq_runFast f _ _ _
        · simp only [cStep, h1, h2, ↓reduceIte]
          exact cRec_eq_runFast f _ _ _
termination_by f

private theorem rec_eq_runFast (f n : Nat) :
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0)
      (fun _ s => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)) f =
    runFast f n 0 0 :=
  cRec_eq_runFast f n 0 0

private def tcLeaf (start hmax umax i : Nat) : Bool × Nat × Nat × Nat :=
  let r := runFast 500 (start + 32 * i) 0 0
  let bh := decide (r.2.1 + r.2.2 ≤ hmax)
  let bu := decide (r.2.2 ≤ umax)
  (decide (r.1 = 1),
   if bh then 1 else 0,
   if bu then 1 else 0,
   if bh && bu then 1 else 0)

private def tcMerge (a b : Bool × Nat × Nat × Nat) : Bool × Nat × Nat × Nat :=
  (a.1 && b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def tcTree (start hmax umax : Nat) : Nat → Nat → Bool × Nat × Nat × Nat
  | 0, off => tcLeaf start hmax umax off
  | d + 1, off => tcMerge (tcTree start hmax umax d off) (tcTree start hmax umax d (off + 2 ^ d))

private theorem tcTree_spec (start hmax umax d off : Nat) :
    let r := tcTree start hmax umax d off
    let xs := myRange off (2 ^ d)
    let w := fun i : Nat => runFast 500 (start + 32 * i) 0 0
    let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ hmax)
    let u := fun i : Nat => decide ((w i).2.2 ≤ umax)
    (r.1 = true → ∀ i, i ∈ xs → (w i).1 = 1) ∧
    (xs.filter h).length = r.2.1 ∧
    (xs.filter u).length = r.2.2.1 ∧
    (xs.filter (fun i => h i && u i)).length = r.2.2.2 := by
  induction d generalizing off with
  | zero =>
    dsimp only [tcTree, tcLeaf, myRange, Nat.pow_zero, List.nil_append, Nat.add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h i hi
      simp at hi
      subst hi
      exact of_decide_eq_true h
    · dsimp only [List.filter]
      cases decide ((runFast 500 (start + 32 * off) 0 0).2.1 + (runFast 500 (start + 32 * off) 0 0).2.2 ≤ hmax) <;> rfl
    · dsimp only [List.filter]
      cases decide ((runFast 500 (start + 32 * off) 0 0).2.2 ≤ umax) <;> rfl
    · dsimp only [List.filter]
      cases decide ((runFast 500 (start + 32 * off) 0 0).2.1 + (runFast 500 (start + 32 * off) 0 0).2.2 ≤ hmax) <;>
        cases decide ((runFast 500 (start + 32 * off) 0 0).2.2 ≤ umax) <;> rfl
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_two]
    dsimp only [tcTree, tcMerge]
    rw [hpow, myRange_add]
    have hL := ih off
    have hR := ih (off + 2 ^ d)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h i hi
      rw [Bool.and_eq_true] at h
      rw [List.mem_append] at hi
      cases hi with
      | inl h1 => exact hL.1 h.1 i h1
      | inr h2 => exact hR.1 h.2 i h2
    · rw [List.filter_append, List.length_append, hL.2.1, hR.2.1]
    · rw [List.filter_append, List.length_append, hL.2.2.1, hR.2.2.1]
    · rw [List.filter_append, List.length_append, hL.2.2.2, hR.2.2.2]

set_option maxHeartbeats 4000000 in
theorem TwoClocks0038Certificate :
by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (4109+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 84); let u := fun i : Nat => decide ((w i).2.2 ≤ 24); let xs := List.range 128; (∀ i : Nat, i < 128 → (w i).1 = 1) ∧ (xs.filter h).length = 72 ∧ (xs.filter u).length = 67 ∧ (xs.filter (fun i => h i && u i)).length = 67 := by
  dsimp only
  simp only [rec_eq_runFast]
  have htree : tcTree 4109 84 24 7 0 = (true, 72, 67, 67) := by
    decide +kernel
  have hspec := tcTree_spec 4109 84 24 7 0
  rw [htree] at hspec
  have hrg : List.range 128 = myRange 0 (2 ^ 7) := (myRange_zero_eq_range 128).symm
  rw [hrg]
  refine ⟨?_, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩
  intro i hi
  have hmem : i ∈ myRange 0 (2 ^ 7) := (mem_myRange 0 (2 ^ 7) i).mpr ⟨Nat.zero_le i, hi⟩
  exact hspec.1 rfl i hmem

end Conjectures.Collatz
