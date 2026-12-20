import Mathlib

theorem Conjectures.Goldbach.AnfwTotientBoundaryExceptionsSixtyeightOnefortyeightOnefiftytwo : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
      (p - 1).Coprime 5 ∧ (q - 1).Coprime 5 ∧ p + q = 68) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
      (p - 1).Coprime 55 ∧ (q - 1).Coprime 55 ∧ p + q = 148) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
      (p + 1).Coprime 5 ∧ (q + 1).Coprime 5 ∧ p + q = 152)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q, hp, hq, h3p, h3q, hc1, hc2, h⟩
    obtain rfl : q = 68 - p := by omega
    have hpb : p ≤ 68 := by omega
    interval_cases p <;> first | omega | (norm_num at hp; done) | (norm_num at hq; done) | (norm_num at hc1; done) | (norm_num at hc2; done) | (revert hc1; decide) | (revert hc2; decide)
  · rintro ⟨p, q, hp, hq, h3p, h3q, hc1, hc2, h⟩
    obtain rfl : q = 148 - p := by omega
    have hpb : p ≤ 148 := by omega
    interval_cases p <;> first | omega | (norm_num at hp; done) | (norm_num at hq; done) | (norm_num at hc1; done) | (norm_num at hc2; done) | (revert hc1; decide) | (revert hc2; decide)
  · rintro ⟨p, q, hp, hq, h3p, h3q, hc1, hc2, h⟩
    obtain rfl : q = 152 - p := by omega
    have hpb : p ≤ 152 := by omega
    interval_cases p <;> first | omega | (norm_num at hp; done) | (norm_num at hq; done) | (norm_num at hc1; done) | (norm_num at hc2; done) | (revert hc1; decide) | (revert hc2; decide)
