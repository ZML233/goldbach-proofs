import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Reference: SatoriYoukai, collatz-step-differences-lean4, FFDefs.lean.
-- Revision d7c92086b8aefc05f5081b6751742bbba2d97c74.
-- Independent kernel certificate for this interval.
namespace Block98305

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

def go : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0,n,e,u => (n,e,u)
  | f+1,n,e,u => if n == 1 then (n,e,u)
                 else if n % 2 == 0 then go f (n/2) (e+1) u
                 else go f ((3*n+1)/2) (e+1) (u+1)

theorem fast (f n e u : Nat) : go f n e u = iter f (n,e,u) := by
  induction f generalizing n e u with
  | zero => rfl
  | succ f ih =>
    by_cases hn : n = 1
    · subst n
      rw [fixed, go]
      rfl
    · rw [front, go]
      simp only [step, beq_iff_eq, hn, ↓reduceIte]
      split <;> apply ih

def ok (n : Nat) : Bool :=
  let s := go 500 n 0 0
  s.1 == 1 && (decide (s.2.1 ≤ 215) &&
    decide (2 ^ s.2.1 * (3 ^ 36 * 100440) ≤ 2 ^ 74 * (3 ^ s.2.2 * n)))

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
theorem segment0 : block 128 98305 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment1 : block 128 98433 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment2 : block 128 98561 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment3 : block 128 98689 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment4 : block 128 98817 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment5 : block 128 98945 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment6 : block 128 99073 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment7 : block 128 99201 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment8 : block 128 99329 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment9 : block 128 99457 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment10 : block 128 99585 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment11 : block 128 99713 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment12 : block 128 99841 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment13 : block 128 99969 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment14 : block 128 100097 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment15 : block 128 100225 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment16 : block 128 100353 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment17 : block 128 100481 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment18 : block 128 100609 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment19 : block 128 100737 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment20 : block 128 100865 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment21 : block 128 100993 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment22 : block 128 101121 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment23 : block 128 101249 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment24 : block 128 101377 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment25 : block 128 101505 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment26 : block 128 101633 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment27 : block 128 101761 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment28 : block 128 101889 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment29 : block 128 102017 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment30 : block 128 102145 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment31 : block 128 102273 = true := by decide +kernel

theorem interval (n : Nat) (hl : 98305 ≤ n) (hu : n ≤ 102400) : ok n = true := by
  by_cases test0_32 : n < 100353
  · by_cases test0_16 : n < 99329
    · by_cases test0_8 : n < 98817
      · by_cases test0_4 : n < 98561
        · by_cases test0_2 : n < 98433
          · exact extract _ _ segment0 n (by omega) (by omega)
          · exact extract _ _ segment1 n (by omega) (by omega)
        · by_cases test2_4 : n < 98689
          · exact extract _ _ segment2 n (by omega) (by omega)
          · exact extract _ _ segment3 n (by omega) (by omega)
      · by_cases test4_8 : n < 99073
        · by_cases test4_6 : n < 98945
          · exact extract _ _ segment4 n (by omega) (by omega)
          · exact extract _ _ segment5 n (by omega) (by omega)
        · by_cases test6_8 : n < 99201
          · exact extract _ _ segment6 n (by omega) (by omega)
          · exact extract _ _ segment7 n (by omega) (by omega)
    · by_cases test8_16 : n < 99841
      · by_cases test8_12 : n < 99585
        · by_cases test8_10 : n < 99457
          · exact extract _ _ segment8 n (by omega) (by omega)
          · exact extract _ _ segment9 n (by omega) (by omega)
        · by_cases test10_12 : n < 99713
          · exact extract _ _ segment10 n (by omega) (by omega)
          · exact extract _ _ segment11 n (by omega) (by omega)
      · by_cases test12_16 : n < 100097
        · by_cases test12_14 : n < 99969
          · exact extract _ _ segment12 n (by omega) (by omega)
          · exact extract _ _ segment13 n (by omega) (by omega)
        · by_cases test14_16 : n < 100225
          · exact extract _ _ segment14 n (by omega) (by omega)
          · exact extract _ _ segment15 n (by omega) (by omega)
  · by_cases test16_32 : n < 101377
    · by_cases test16_24 : n < 100865
      · by_cases test16_20 : n < 100609
        · by_cases test16_18 : n < 100481
          · exact extract _ _ segment16 n (by omega) (by omega)
          · exact extract _ _ segment17 n (by omega) (by omega)
        · by_cases test18_20 : n < 100737
          · exact extract _ _ segment18 n (by omega) (by omega)
          · exact extract _ _ segment19 n (by omega) (by omega)
      · by_cases test20_24 : n < 101121
        · by_cases test20_22 : n < 100993
          · exact extract _ _ segment20 n (by omega) (by omega)
          · exact extract _ _ segment21 n (by omega) (by omega)
        · by_cases test22_24 : n < 101249
          · exact extract _ _ segment22 n (by omega) (by omega)
          · exact extract _ _ segment23 n (by omega) (by omega)
    · by_cases test24_32 : n < 101889
      · by_cases test24_28 : n < 101633
        · by_cases test24_26 : n < 101505
          · exact extract _ _ segment24 n (by omega) (by omega)
          · exact extract _ _ segment25 n (by omega) (by omega)
        · by_cases test26_28 : n < 101761
          · exact extract _ _ segment26 n (by omega) (by omega)
          · exact extract _ _ segment27 n (by omega) (by omega)
      · by_cases test28_32 : n < 102145
        · by_cases test28_30 : n < 102017
          · exact extract _ _ segment28 n (by omega) (by omega)
          · exact extract _ _ segment29 n (by omega) (by omega)
        · by_cases test30_32 : n < 102273
          · exact extract _ _ segment30 n (by omega) (by omega)
          · exact extract _ _ segment31 n (by omega) (by omega)

end Block98305
open Block98305

theorem Block98305.assemble (run : Nat → Nat × Nat × Nat)
    (eq : run = fun n => go 500 n 0 0) :
        run 100440 = (1, 74, 36) ∧ (run 100167).2.1 = 215 ∧
        (∀ n : Nat, 98305 ≤ n → n ≤ 102400 → (run n).1 = 1 ∧ (run n).2.1 ≤ 215 ∧ 2 ^ (run n).2.1 * (3 ^ 36 * 100440) ≤ 2 ^ 74 * (3 ^ (run n).2.2 * n)) := by
  subst run
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro n hl hu
    have h := interval n hl hu
    simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h

theorem Conjectures.Collatz.ResidueBlock0024Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 100440 = (1, 74, 36) ∧ (run 100167).2.1 = 215 ∧
        (∀ n : Nat, 98305 ≤ n → n ≤ 102400 → (run n).1 = 1 ∧ (run n).2.1 ≤ 215 ∧ 2 ^ (run n).2.1 * (3 ^ 36 * 100440) ≤ 2 ^ 74 * (3 ^ (run n).2.2 * n))) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = go f n 0 0 := (fast f n 0 0).symm
  exact Block98305.assemble run (funext (eq 500))
