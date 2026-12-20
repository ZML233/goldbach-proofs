import Mathlib

theorem Conjectures.Goldbach.AnfwMicrowindowRatioBoundsAndOnetwentyfourMiss : (by
  classical
  exact
    (∀ k p q n : ℕ, 2 ≤ k → p ≤ n → p + q = 2 * n → k * (n - p) < n →
      (k - 1) * q < (k + 1) * p) ∧
    (¬ ∃ p : ℕ, p.Prime ∧ (124 - p).Prime ∧ p ≤ 62 ∧ 12 * (62 - p) < 62)) := by
  refine ⟨?_, ?_⟩
  · intro k p q n hk hp hsum hlt
    have hsum' : (p : ℤ) + q = 2 * n := by exact_mod_cast hsum
    have hq : (q : ℤ) = 2 * n - p := by linarith
    have hlt' : (k : ℤ) * n - (k : ℤ) * p < n := by
      have h : ((k * (n - p) : ℕ) : ℤ) < n := by exact_mod_cast hlt
      rw [Nat.cast_mul, Nat.cast_sub hp, mul_sub] at h
      exact h
    have heq : ((k : ℤ) + 1) * p - ((k : ℤ) - 1) * q =
        2 * ((n : ℤ) - ((k : ℤ) * n - (k : ℤ) * p)) := by
      rw [hq]
      ring
    have hgoal : ((k : ℤ) - 1) * q < ((k : ℤ) + 1) * p := by linarith
    by_contra h
    push Not at h
    have h' : ((k : ℤ) + 1) * p ≤ ((k : ℤ) - 1) * q := by
      have hnat : (((k + 1) * p : ℕ) : ℤ) ≤ (((k - 1) * q : ℕ) : ℤ) := by
        exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hnat
      exact hnat
    linarith
  · rintro ⟨p, hp, hq, hp62, hwin⟩
    have hp_lo : 57 ≤ p := by omega
    interval_cases p <;> first | (norm_num at hp; done) | (norm_num at hq; done)
