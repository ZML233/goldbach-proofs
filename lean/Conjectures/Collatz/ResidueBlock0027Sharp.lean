import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Reference: SatoriYoukai, collatz-step-differences-lean4, FFDefs.lean.
-- Revision d7c92086b8aefc05f5081b6751742bbba2d97c74.
-- Independent kernel certificate for this interval.
namespace Block110593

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
  s.1 == 1 && (decide (s.2.1 ≤ 204) &&
    decide (2 ^ s.2.1 * (3 ^ 34 * 112992) ≤ 2 ^ 71 * (3 ^ s.2.2 * n)))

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
theorem segment0 : block 128 110593 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment1 : block 128 110721 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment2 : block 128 110849 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment3 : block 128 110977 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment4 : block 128 111105 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment5 : block 128 111233 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment6 : block 128 111361 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment7 : block 128 111489 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment8 : block 128 111617 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment9 : block 128 111745 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment10 : block 128 111873 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment11 : block 128 112001 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment12 : block 128 112129 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment13 : block 128 112257 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment14 : block 128 112385 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment15 : block 128 112513 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment16 : block 128 112641 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment17 : block 128 112769 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment18 : block 128 112897 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment19 : block 128 113025 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment20 : block 128 113153 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment21 : block 128 113281 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment22 : block 128 113409 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment23 : block 128 113537 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment24 : block 128 113665 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment25 : block 128 113793 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment26 : block 128 113921 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment27 : block 128 114049 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment28 : block 128 114177 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment29 : block 128 114305 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment30 : block 128 114433 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment31 : block 128 114561 = true := by decide +kernel

theorem interval (n : Nat) (hl : 110593 ≤ n) (hu : n ≤ 114688) : ok n = true := by
  by_cases test0_32 : n < 112641
  · by_cases test0_16 : n < 111617
    · by_cases test0_8 : n < 111105
      · by_cases test0_4 : n < 110849
        · by_cases test0_2 : n < 110721
          · exact extract _ _ segment0 n (by omega) (by omega)
          · exact extract _ _ segment1 n (by omega) (by omega)
        · by_cases test2_4 : n < 110977
          · exact extract _ _ segment2 n (by omega) (by omega)
          · exact extract _ _ segment3 n (by omega) (by omega)
      · by_cases test4_8 : n < 111361
        · by_cases test4_6 : n < 111233
          · exact extract _ _ segment4 n (by omega) (by omega)
          · exact extract _ _ segment5 n (by omega) (by omega)
        · by_cases test6_8 : n < 111489
          · exact extract _ _ segment6 n (by omega) (by omega)
          · exact extract _ _ segment7 n (by omega) (by omega)
    · by_cases test8_16 : n < 112129
      · by_cases test8_12 : n < 111873
        · by_cases test8_10 : n < 111745
          · exact extract _ _ segment8 n (by omega) (by omega)
          · exact extract _ _ segment9 n (by omega) (by omega)
        · by_cases test10_12 : n < 112001
          · exact extract _ _ segment10 n (by omega) (by omega)
          · exact extract _ _ segment11 n (by omega) (by omega)
      · by_cases test12_16 : n < 112385
        · by_cases test12_14 : n < 112257
          · exact extract _ _ segment12 n (by omega) (by omega)
          · exact extract _ _ segment13 n (by omega) (by omega)
        · by_cases test14_16 : n < 112513
          · exact extract _ _ segment14 n (by omega) (by omega)
          · exact extract _ _ segment15 n (by omega) (by omega)
  · by_cases test16_32 : n < 113665
    · by_cases test16_24 : n < 113153
      · by_cases test16_20 : n < 112897
        · by_cases test16_18 : n < 112769
          · exact extract _ _ segment16 n (by omega) (by omega)
          · exact extract _ _ segment17 n (by omega) (by omega)
        · by_cases test18_20 : n < 113025
          · exact extract _ _ segment18 n (by omega) (by omega)
          · exact extract _ _ segment19 n (by omega) (by omega)
      · by_cases test20_24 : n < 113409
        · by_cases test20_22 : n < 113281
          · exact extract _ _ segment20 n (by omega) (by omega)
          · exact extract _ _ segment21 n (by omega) (by omega)
        · by_cases test22_24 : n < 113537
          · exact extract _ _ segment22 n (by omega) (by omega)
          · exact extract _ _ segment23 n (by omega) (by omega)
    · by_cases test24_32 : n < 114177
      · by_cases test24_28 : n < 113921
        · by_cases test24_26 : n < 113793
          · exact extract _ _ segment24 n (by omega) (by omega)
          · exact extract _ _ segment25 n (by omega) (by omega)
        · by_cases test26_28 : n < 114049
          · exact extract _ _ segment26 n (by omega) (by omega)
          · exact extract _ _ segment27 n (by omega) (by omega)
      · by_cases test28_32 : n < 114433
        · by_cases test28_30 : n < 114305
          · exact extract _ _ segment28 n (by omega) (by omega)
          · exact extract _ _ segment29 n (by omega) (by omega)
        · by_cases test30_32 : n < 114561
          · exact extract _ _ segment30 n (by omega) (by omega)
          · exact extract _ _ segment31 n (by omega) (by omega)

end Block110593
open Block110593

theorem Block110593.assemble (run : Nat → Nat × Nat × Nat)
    (eq : run = fun n => go 500 n 0 0) :
        run 112992 = (1, 71, 34) ∧ (run 111451).2.1 = 204 ∧
        (∀ n : Nat, 110593 ≤ n → n ≤ 114688 → (run n).1 = 1 ∧ (run n).2.1 ≤ 204 ∧ 2 ^ (run n).2.1 * (3 ^ 34 * 112992) ≤ 2 ^ 71 * (3 ^ (run n).2.2 * n)) := by
  subst run
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro n hl hu
    have h := interval n hl hu
    simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h

theorem Conjectures.Collatz.ResidueBlock0027Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 112992 = (1, 71, 34) ∧ (run 111451).2.1 = 204 ∧
        (∀ n : Nat, 110593 ≤ n → n ≤ 114688 → (run n).1 = 1 ∧ (run n).2.1 ≤ 204 ∧ 2 ^ (run n).2.1 * (3 ^ 34 * 112992) ≤ 2 ^ 71 * (3 ^ (run n).2.2 * n))) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = go f n 0 0 := (fast f n 0 0).symm
  exact Block110593.assemble run (funext (eq 500))
