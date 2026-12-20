import Mathlib

theorem Conjectures.Goldbach.AnfwHighslopeBoundaryExceptionsFortysixEightyfiveOnesixteen : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + 15 * q = 46) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + 12 * q = 85) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + 13 * q = 116)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q, _, _, hp3, hq3, heq⟩
    omega
  · rintro ⟨p, q, hp, hq, hp3, hq3, heq⟩
    have hqle : q ≤ 6 := by omega
    interval_cases q
    · have h : p = 49 := by omega
      rw [h] at hp
      norm_num at hp
    · norm_num at hq
    · have h : p = 25 := by omega
      rw [h] at hp
      norm_num at hp
    · norm_num at hq
  · rintro ⟨p, q, hp, hq, hp3, hq3, heq⟩
    have hqle : q ≤ 8 := by omega
    interval_cases q
    · have h : p = 77 := by omega
      rw [h] at hp
      norm_num at hp
    · norm_num at hq
    · have h : p = 51 := by omega
      rw [h] at hp
      norm_num at hp
    · norm_num at hq
    · have h : p = 25 := by omega
      rw [h] at hp
      norm_num at hp
    · norm_num at hq
