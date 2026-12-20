import Mathlib

theorem Conjectures.Goldbach.AnfwConstellationGaptenBisexyAndBeattyBoundaryMisses : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ (p + 10).Prime ∧ q.Prime ∧ (q + 10).Prime ∧ p + q = 8) ∧
    (∀ p : ℕ, p.Prime → ((6 < p ∧ (p - 6).Prime) ∨ (p + 6).Prime) → 5 ≤ p) ∧
    (¬ ∃ p q m₁ m₂ : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧
      3 * p ^ 2 < 5 * m₁ ^ 2 ∧ 5 * m₁ ^ 2 < 3 * (p + 1) ^ 2 ∧
      3 * q ^ 2 < 5 * m₂ ^ 2 ∧ 5 * m₂ ^ 2 < 3 * (q + 1) ^ 2 ∧ p + q = 20)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q, hp, hp10, hq, hq10, hs⟩
    have hp8 : p ≤ 8 := by omega
    have hq8 : q ≤ 8 := by omega
    interval_cases p <;> interval_cases q <;> (try omega) <;> revert hp hq hp10 hq10 <;> norm_num
  · intro p hp h
    by_contra hlt
    push Not at hlt
    interval_cases p <;> revert hp h <;> norm_num
  · rintro ⟨p, q, m₁, m₂, hp, hq, hp3, hq3, h1, h2, h3, h4, hs⟩
    have hp' : p ≤ 17 := by omega
    have hq' : q ≤ 17 := by omega
    have hm1 : m₁ < 15 := by nlinarith
    have hm2 : m₂ < 15 := by nlinarith
    simp only [sq] at h1 h2 h3 h4
    interval_cases p <;> interval_cases q <;> (try omega) <;>
      (try (revert hp hq; norm_num; done)) <;>
      interval_cases m₁ <;> (try omega) <;> interval_cases m₂ <;> omega
