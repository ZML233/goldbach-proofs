import Mathlib

theorem Conjectures.Goldbach.AnfwMicrowindowFifthPowerHierarchyAndFortyfourMiss : (by
  classical
  exact
    (∀ n p : ℕ, 1 ≤ n → p ≤ n → (n - p) ^ 5 ≤ n ^ 3 → (n - p) ^ 5 ≤ n ^ 4) ∧
    (¬ ∃ p : ℕ, p.Prime ∧ (44 - p).Prime ∧ p ≤ 22 ∧ (22 - p) ^ 5 ≤ 22 ^ 3)) := by
  classical
  constructor
  · intro n p hn _ h
    exact le_trans h (Nat.pow_le_pow_right hn (by decide))
  · rintro ⟨p, hp, hq, hple, hpow⟩
    have hge : 16 ≤ p := by
      by_contra hlt
      have h7 : 7 ≤ 22 - p := by omega
      have h75 : 7 ^ 5 ≤ (22 - p) ^ 5 := Nat.pow_le_pow_left h7 5
      norm_num at hpow h75
      omega
    interval_cases p <;> first | (norm_num at hp; done) | (norm_num at hq; done)
