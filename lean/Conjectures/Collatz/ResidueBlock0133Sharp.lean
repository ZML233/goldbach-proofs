import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Reference: SatoriYoukai, collatz-step-differences-lean4, FFDefs.lean.
-- Revision d7c92086b8aefc05f5081b6751742bbba2d97c74.
-- Independent kernel certificate for this interval.
namespace Block544769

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

def ok (n : Nat) : Bool :=
  let s := go 500 n 0 0
  Nat.beq s.1 1 && (Nat.ble s.2.1 284 &&
    Nat.ble (Nat.mul (Nat.pow 2 s.2.1) (3 ^ 25 * 544772)) (Nat.mul (2 ^ 59) (Nat.mul (Nat.pow 3 s.2.2) n)))

def block : Nat → Nat → Bool
  | 0,_ => true
  | k+1,m => block k m && ok (m+k)

theorem extract (k m : Nat) (h : block k m = true) (n : Nat) (hl : m ≤ n)
    (hu : n < m+k) : ok n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    by_cases eq : n = m + k
    · exact eq.symm ▸ h.2
    · exact ih h.1 (by omega)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment0 : block 512 544769 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment1 : block 512 545281 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment2 : block 512 545793 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment3 : block 512 546305 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment4 : block 512 546817 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment5 : block 512 547329 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment6 : block 512 547841 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment7 : block 512 548353 = true := by decide +kernel

theorem interval (n : Nat) (hl : 544769 ≤ n) (hu : n ≤ 548864) : ok n = true := by
  by_cases test0_8 : n < 546817
  · by_cases test0_4 : n < 545793
    · by_cases test0_2 : n < 545281
      · exact extract _ _ segment0 n (by omega) (by omega)
      · exact extract _ _ segment1 n (by omega) (by omega)
    · by_cases test2_4 : n < 546305
      · exact extract _ _ segment2 n (by omega) (by omega)
      · exact extract _ _ segment3 n (by omega) (by omega)
  · by_cases test4_8 : n < 547841
    · by_cases test4_6 : n < 547329
      · exact extract _ _ segment4 n (by omega) (by omega)
      · exact extract _ _ segment5 n (by omega) (by omega)
    · by_cases test6_8 : n < 548353
      · exact extract _ _ segment6 n (by omega) (by omega)
      · exact extract _ _ segment7 n (by omega) (by omega)

end Block544769
open Block544769

theorem Block544769.assemble (run : Nat → Nat × Nat × Nat)
    (eq : run = fun n => go 500 n 0 0) :
        run 544772 = (1, 59, 25) ∧ (run 546681).2.1 = 284 ∧
        (∀ n : Nat, 544769 ≤ n → n ≤ 548864 → (run n).1 = 1 ∧ (run n).2.1 ≤ 284 ∧ 2 ^ (run n).2.1 * (3 ^ 25 * 544772) ≤ 2 ^ 59 * (3 ^ (run n).2.2 * n)) := by
  subst run
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro n hl hu
    have h := interval n hl hu
    simp only [ok, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    exact h

theorem Conjectures.Collatz.ResidueBlock0133Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 544772 = (1, 59, 25) ∧ (run 546681).2.1 = 284 ∧
        (∀ n : Nat, 544769 ≤ n → n ≤ 548864 → (run n).1 = 1 ∧ (run n).2.1 ≤ 284 ∧ 2 ^ (run n).2.1 * (3 ^ 25 * 544772) ≤ 2 ^ 59 * (3 ^ (run n).2.2 * n))) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = go f n 0 0 := (fast f n 0 0).symm
  exact Block544769.assemble run (funext (eq 500))
