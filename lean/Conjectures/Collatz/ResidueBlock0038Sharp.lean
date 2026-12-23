import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Reference: SatoriYoukai, collatz-step-differences-lean4, FFDefs.lean.
-- Revision d7c92086b8aefc05f5081b6751742bbba2d97c74.
-- Independent kernel certificate for this interval.
namespace Block155649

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
  s.1 == 1 && (decide (s.2.1 ≤ 241) &&
    decide (2 ^ s.2.1 * (3 ^ 40 * 158721) ≤ 2 ^ 81 * (3 ^ s.2.2 * n)))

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
theorem segment0 : block 128 155649 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment1 : block 128 155777 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment2 : block 128 155905 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment3 : block 128 156033 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment4 : block 128 156161 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment5 : block 128 156289 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment6 : block 128 156417 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment7 : block 128 156545 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment8 : block 128 156673 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment9 : block 128 156801 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment10 : block 128 156929 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment11 : block 128 157057 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment12 : block 128 157185 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment13 : block 128 157313 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment14 : block 128 157441 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment15 : block 128 157569 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment16 : block 128 157697 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment17 : block 128 157825 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment18 : block 128 157953 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment19 : block 128 158081 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment20 : block 128 158209 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment21 : block 128 158337 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment22 : block 128 158465 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment23 : block 128 158593 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment24 : block 128 158721 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment25 : block 128 158849 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment26 : block 128 158977 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment27 : block 128 159105 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment28 : block 128 159233 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment29 : block 128 159361 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment30 : block 128 159489 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 32768 in
theorem segment31 : block 128 159617 = true := by decide +kernel

theorem interval (n : Nat) (hl : 155649 ≤ n) (hu : n ≤ 159744) : ok n = true := by
  by_cases test0_32 : n < 157697
  · by_cases test0_16 : n < 156673
    · by_cases test0_8 : n < 156161
      · by_cases test0_4 : n < 155905
        · by_cases test0_2 : n < 155777
          · exact extract _ _ segment0 n (by omega) (by omega)
          · exact extract _ _ segment1 n (by omega) (by omega)
        · by_cases test2_4 : n < 156033
          · exact extract _ _ segment2 n (by omega) (by omega)
          · exact extract _ _ segment3 n (by omega) (by omega)
      · by_cases test4_8 : n < 156417
        · by_cases test4_6 : n < 156289
          · exact extract _ _ segment4 n (by omega) (by omega)
          · exact extract _ _ segment5 n (by omega) (by omega)
        · by_cases test6_8 : n < 156545
          · exact extract _ _ segment6 n (by omega) (by omega)
          · exact extract _ _ segment7 n (by omega) (by omega)
    · by_cases test8_16 : n < 157185
      · by_cases test8_12 : n < 156929
        · by_cases test8_10 : n < 156801
          · exact extract _ _ segment8 n (by omega) (by omega)
          · exact extract _ _ segment9 n (by omega) (by omega)
        · by_cases test10_12 : n < 157057
          · exact extract _ _ segment10 n (by omega) (by omega)
          · exact extract _ _ segment11 n (by omega) (by omega)
      · by_cases test12_16 : n < 157441
        · by_cases test12_14 : n < 157313
          · exact extract _ _ segment12 n (by omega) (by omega)
          · exact extract _ _ segment13 n (by omega) (by omega)
        · by_cases test14_16 : n < 157569
          · exact extract _ _ segment14 n (by omega) (by omega)
          · exact extract _ _ segment15 n (by omega) (by omega)
  · by_cases test16_32 : n < 158721
    · by_cases test16_24 : n < 158209
      · by_cases test16_20 : n < 157953
        · by_cases test16_18 : n < 157825
          · exact extract _ _ segment16 n (by omega) (by omega)
          · exact extract _ _ segment17 n (by omega) (by omega)
        · by_cases test18_20 : n < 158081
          · exact extract _ _ segment18 n (by omega) (by omega)
          · exact extract _ _ segment19 n (by omega) (by omega)
      · by_cases test20_24 : n < 158465
        · by_cases test20_22 : n < 158337
          · exact extract _ _ segment20 n (by omega) (by omega)
          · exact extract _ _ segment21 n (by omega) (by omega)
        · by_cases test22_24 : n < 158593
          · exact extract _ _ segment22 n (by omega) (by omega)
          · exact extract _ _ segment23 n (by omega) (by omega)
    · by_cases test24_32 : n < 159233
      · by_cases test24_28 : n < 158977
        · by_cases test24_26 : n < 158849
          · exact extract _ _ segment24 n (by omega) (by omega)
          · exact extract _ _ segment25 n (by omega) (by omega)
        · by_cases test26_28 : n < 159105
          · exact extract _ _ segment26 n (by omega) (by omega)
          · exact extract _ _ segment27 n (by omega) (by omega)
      · by_cases test28_32 : n < 159489
        · by_cases test28_30 : n < 159361
          · exact extract _ _ segment28 n (by omega) (by omega)
          · exact extract _ _ segment29 n (by omega) (by omega)
        · by_cases test30_32 : n < 159617
          · exact extract _ _ segment30 n (by omega) (by omega)
          · exact extract _ _ segment31 n (by omega) (by omega)

end Block155649
open Block155649

theorem Block155649.assemble (run : Nat → Nat × Nat × Nat)
    (eq : run = fun n => go 500 n 0 0) :
        run 158721 = (1, 81, 40) ∧ (run 156159).2.1 = 241 ∧
        (∀ n : Nat, 155649 ≤ n → n ≤ 159744 → (run n).1 = 1 ∧ (run n).2.1 ≤ 241 ∧ 2 ^ (run n).2.1 * (3 ^ 40 * 158721) ≤ 2 ^ 81 * (3 ^ (run n).2.2 * n)) := by
  subst run
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro n hl hu
    have h := interval n hl hu
    simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h

theorem Conjectures.Collatz.ResidueBlock0038Sharp : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
        let run := fun n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) 500
        run 158721 = (1, 81, 40) ∧ (run 156159).2.1 = 241 ∧
        (∀ n : Nat, 155649 ≤ n → n ≤ 159744 → (run n).1 = 1 ∧ (run n).2.1 ≤ 241 ∧ 2 ^ (run n).2.1 * (3 ^ 40 * 158721) ≤ 2 ^ 81 * (3 ^ (run n).2.2 * n))) := by
  intro a run
  have eq (f n : Nat) : Nat.rec (motive := fun _ => Nat × Nat × Nat) (n,0,0)
      (fun _ s => a s) f = go f n 0 0 := (fast f n 0 0).symm
  exact Block155649.assemble run (funext (eq 500))
