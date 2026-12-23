import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Two-clock statistics in the sense of Banthia.
-- Step convention as in SatoriYoukai, FFDefs.lean, recordCounts.
-- Independent proof for these 512 indices.
namespace Double16411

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


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem check (run : Nat → Nat → Nat × Nat × Nat)
    (eq : run = fun f n => go f n 0 0) :
    let w := fun i : Nat => run 500 (16411+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 98); let u := fun i : Nat => decide ((w i).2.2 ≤ 28); let xs := List.range 512; (∀ i : Nat, i < 512 → (w i).1 = 1) ∧ (xs.filter h).length = 230 ∧ (xs.filter u).length = 183 ∧ (xs.filter (fun i => h i && u i)).length = 183 := by
  subst run
  dsimp only
  constructor
  · have all : (List.range 512).all (fun i => (go 500 (16411+32*i) 0 0).1 == 1) = true :=
      by decide +kernel
    intro i hi
    exact beq_iff_eq.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  · decide +kernel
end Double16411

theorem Conjectures.Collatz.TwoClocks0077Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (16411+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 98); let u := fun i : Nat => decide ((w i).2.2 ≤ 28); let xs := List.range 512; (∀ i : Nat, i < 512 → (w i).1 = 1) ∧ (xs.filter h).length = 230 ∧ (xs.filter u).length = 183 ∧ (xs.filter (fun i => h i && u i)).length = 183) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = Double16411.go f n 0 0 := (Double16411.fast f n 0 0).symm
  exact Double16411.check run (funext fun f => funext (eq f))
