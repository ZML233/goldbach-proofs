import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Two-clock statistics in the sense of Banthia.
-- Step convention as in SatoriYoukai, FFDefs.lean, recordCounts.
-- Adapted from the verified TwoClocks0094Certificate proof by fyyyaug, Apache-2.0.
namespace Double524291

def step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def iter (f : Nat) (s : Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat × Nat × Nat) s (fun _ t => step t) f

theorem front (f : Nat) (s : Nat × Nat × Nat) : iter (f+1) s = iter f (step s) := by
  induction f with
  | zero => rfl
  | succ f ih => exact congrArg step ih

theorem fixed (f e u : Nat) : iter f (1,e,u) = (1,e,u) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [front]; exact ih

theorem iter_add (f g : Nat) (s : Nat × Nat × Nat) : iter (f+g) s = iter f (iter g s) := by
  induction g generalizing s with
  | zero => rfl
  | succ g ih =>
    rw [show f + (g+1) = (f+g) + 1 by omega, front, ih (step s), ← front]

def go (f : Nat) : Nat → Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat × Nat)
    (fun n e u => (n,e,u))
    (fun _ g n e u =>
      bif Nat.beq n 1 then (n,e,u)
      else bif Nat.beq (Nat.mod n 2) 0 then g (Nat.div n 2) (Nat.add e 1) u
      else g (Nat.div (Nat.add (Nat.mul 3 n) 1) 2) (Nat.add e 1) (Nat.add u 1)) f

theorem fast (f n e u : Nat) : go f n e u = iter f (n,e,u) := by
  induction f generalizing n e u with
  | zero => rfl
  | succ f ih =>
    change (bif n == 1 then (n,e,u) else bif n % 2 == 0 then go f (n/2) (e+1) u
      else go f ((3*n+1)/2) (e+1) (u+1)) = _
    by_cases hn : n = 1
    · subst n
      rw [fixed]
      rfl
    · rw [front]
      have f1 : (n == 1) = false := by simpa only [beq_eq_false_iff_ne] using hn
      by_cases he : n % 2 = 0
      · have f2 : (n % 2 == 0) = true := by simp [he]
        rw [f1, f2]
        simp only [step, hn, he, ↓reduceIte]
        exact ih _ _ _
      · have f2 : (n % 2 == 0) = false := by simpa only [beq_eq_false_iff_ne] using he
        rw [f1, f2]
        simp only [step, hn, he, ↓reduceIte]
        exact ih _ _ _


-- Along a finite accelerated trajectory, an odd step increases
-- twice the state by at most a factor four. This yields a clock bound
-- independent of eventual convergence.
theorem clock_bound (b f n e u : Nat) (hn : 0 < n)
    (h : 2^e * n < 2^(b + 2*u)) :
    (iter f (n,e,u)).2.1 < b + 2 * (iter f (n,e,u)).2.2 := by
  induction f generalizing n e u with
  | zero =>
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn) h)
  | succ f ih =>
    rw [front]
    by_cases ho : n = 1
    · subst n
      exact ih _ _ _ hn h
    by_cases he : n % 2 = 0
    · simp only [step, ho, he, ↓reduceIte]
      apply ih _ _ _ (by omega)
      rw [pow_succ, Nat.mul_assoc, show 2 * (n/2) = n by omega]
      exact h
    · simp only [step, ho, he, ↓reduceIte]
      apply ih _ _ _ (by omega)
      calc
        2^(e+1) * ((3*n+1)/2) = 2^e * (2 * ((3*n+1)/2)) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ 2^e * (n * 4) := Nat.mul_le_mul_left _ (by omega)
        _ = 2^e * n * 4 := (Nat.mul_assoc _ _ _).symm
        _ < 2^(b + 2*u) * 4 := Nat.mul_lt_mul_of_pos_right h (by decide)
        _ = 2^(b + 2*(u+1)) := by rw [show b + 2*(u+1) = b + 2*u + 2 by omega, pow_add (2 : Nat) (b + 2*u) 2, show (2 : Nat)^2 = 4 by decide]

theorem included (f n b m : Nat) (hn : 0 < n) (hb : n < 2^b)
    (hu : (go f n 0 0).2.2 ≤ m) :
    (go f n 0 0).2.1 + (go f n 0 0).2.2 < b + 3*m := by
  rw [fast] at hu ⊢
  have h := clock_bound b f n 0 0 hn (by simpa only [pow_zero, one_mul, Nat.mul_zero, Nat.add_zero] using hb)
  omega

-- Once the trajectory is at 1 the remaining fuel is irrelevant.
theorem go_fuel (K f n e u : Nat) (h : (go K n e u).1 = 1) : go (K+f) n e u = go K n e u := by
  rw [fast] at h
  obtain ⟨e2, u2, hv⟩ : ∃ e2 u2, iter K (n,e,u) = (1, e2, u2) := by
    refine ⟨(iter K (n,e,u)).2.1, (iter K (n,e,u)).2.2, ?_⟩
    apply Prod.ext
    · exact h
    · rfl
  calc go (K+f) n e u
      = iter (K+f) (n,e,u) := fast (K+f) n e u
    _ = iter (f+K) (n,e,u) := by rw [show K + f = f + K by omega]
    _ = iter f (iter K (n,e,u)) := iter_add f K (n,e,u)
    _ = iter f (1, e2, u2) := by rw [hv]
    _ = (1, e2, u2) := fixed f e2 u2
    _ = iter K (n,e,u) := hv.symm
    _ = go K n e u := (fast K n e u).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem check (run : Nat → Nat → Nat × Nat × Nat)
    (eq : run = fun f n => go f n 0 0) :
    let w := fun i : Nat => run 500 (524291+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 133); let u := fun i : Nat => decide ((w i).2.2 ≤ 38); let xs := List.range 16384; (∀ i : Nat, i < 16384 → (w i).1 = 1) ∧ (xs.filter h).length = 8810 ∧ (xs.filter u).length = 7579 ∧ (xs.filter (fun i => h i && u i)).length = 7579 := by
  subst run
  intro w h u xs
  have bundle : ((List.range 16384).all (fun i => (go 413 (524291+32*i) 0 0).1 == 1) = true) ∧ (((List.range 16384).filter (fun i => decide ((go 413 (524291+32*i) 0 0).2.1 + (go 413 (524291+32*i) 0 0).2.2 ≤ 133))).length = 8810) ∧ (((List.range 16384).filter (fun i => decide ((go 413 (524291+32*i) 0 0).2.2 ≤ 38))).length = 7579) := by
    decide +kernel
  have allK : ((List.range 16384).all (fun i => (go 413 (524291+32*i) 0 0).1 == 1) = true) := bundle.1
  have wK : ∀ i : Nat, i < 16384 → go 500 (524291+32*i) 0 0 = go 413 (524291+32*i) 0 0 := by
    intro i hi
    have h1 : (go 413 (524291+32*i) 0 0).1 = 1 :=
      beq_iff_eq.mp (List.all_eq_true.mp allK i (List.mem_range.mpr hi))
    have h2 := go_fuel 413 (500 - 413) (524291+32*i) 0 0 h1
    rwa [show 413 + (500 - 413) = 500 by omega] at h2
  have sub : xs.filter (fun i => h i && u i) = xs.filter u := by
    apply List.filter_congr
    intro i hi
    have ir : i < 16384 := List.mem_range.mp hi
    by_cases a : (w i).2.2 ≤ 38
    · have g : (w i).2.1 + (w i).2.2 ≤ 133 := by
        have bnd := included 500 (524291 + 32*i) 20 38 (by omega)
          (by change 524291 + 32*i < 1048576; omega) a
        change (w i).2.1 + (w i).2.2 < 134 at bnd
        omega
      simp only [h, u, decide_eq_true g, decide_eq_true a, Bool.and_self]
    · simp only [u, decide_eq_false a, Bool.and_false]
  rw [sub]
  suffices hg : (∀ i : Nat, i < 16384 → (w i).1 = 1) ∧
      (xs.filter h).length = 8810 ∧ (xs.filter u).length = 7579 from
    ⟨hg.1,hg.2.1,hg.2.2,hg.2.2⟩
  constructor
  · intro i hi
    change (go 500 (524291+32*i) 0 0).1 = 1
    rw [wK i hi]
    exact beq_iff_eq.mp (List.all_eq_true.mp allK i (List.mem_range.mpr hi))
  · have hf : xs.filter h = (List.range 16384).filter (fun i => decide ((go 413 (524291+32*i) 0 0).2.1 + (go 413 (524291+32*i) 0 0).2.2 ≤ 133)) := by
      apply List.filter_congr
      intro i hi
      have ir : i < 16384 := List.mem_range.mp hi
      change decide ((go 500 (524291+32*i) 0 0).2.1 + (go 500 (524291+32*i) 0 0).2.2 ≤ 133) = decide ((go 413 (524291+32*i) 0 0).2.1 + (go 413 (524291+32*i) 0 0).2.2 ≤ 133)
      rw [wK i ir]
    have hu : xs.filter u = (List.range 16384).filter (fun i => decide ((go 413 (524291+32*i) 0 0).2.2 ≤ 38)) := by
      apply List.filter_congr
      intro i hi
      have ir : i < 16384 := List.mem_range.mp hi
      change decide ((go 500 (524291+32*i) 0 0).2.2 ≤ 38) = decide ((go 413 (524291+32*i) 0 0).2.2 ≤ 38)
      rw [wK i ir]
    rw [hf, hu]
    exact ⟨bundle.2.1, bundle.2.2⟩
end Double524291

theorem Conjectures.Collatz.TwoClocks0145Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (524291+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 133); let u := fun i : Nat => decide ((w i).2.2 ≤ 38); let xs := List.range 16384; (∀ i : Nat, i < 16384 → (w i).1 = 1) ∧ (xs.filter h).length = 8810 ∧ (xs.filter u).length = 7579 ∧ (xs.filter (fun i => h i && u i)).length = 7579) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = Double524291.go f n 0 0 := (Double524291.fast f n 0 0).symm
  exact Double524291.check run (funext fun f => funext (eq f))
