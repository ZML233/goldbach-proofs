import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfwDualformBoundaryExceptionsSeventeenThroughOnesixthree : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 2 * p + 3 * q = 17) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 4 * p + 3 * q = 55) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 * p + 5 * q = 62) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ 2 * p + 5 * q = 163)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨p, q, hp, hq, hpl, hql, hs⟩
  · have test : ∀ x : Fin 4, 3 ≤ x.val → x.val.Prime →
        (17 - 3 * x.val) % 2 = 0 → ¬ ((17 - 3 * x.val) / 2).Prime := by decide
    have h := test ⟨q, by omega⟩ hql hq
    change (17 - 3 * q) % 2 = 0 → ¬ ((17 - 3 * q) / 2).Prime at h
    rw [show (17 - 3 * q) / 2 = p by omega] at h
    exact h (by omega) hp
  · have test : ∀ x : Fin 15, 3 ≤ x.val → x.val.Prime →
        (55 - 3 * x.val) % 4 = 0 → ¬ ((55 - 3 * x.val) / 4).Prime := by decide
    have h := test ⟨q, by omega⟩ hql hq
    change (55 - 3 * q) % 4 = 0 → ¬ ((55 - 3 * q) / 4).Prime at h
    rw [show (55 - 3 * q) / 4 = p by omega] at h
    exact h (by omega) hp
  · have test : ∀ x : Fin 11, 3 ≤ x.val → x.val.Prime →
        (62 - 5 * x.val) % 3 = 0 → ¬ ((62 - 5 * x.val) / 3).Prime := by decide
    have h := test ⟨q, by omega⟩ hql hq
    change (62 - 5 * q) % 3 = 0 → ¬ ((62 - 5 * q) / 3).Prime at h
    rw [show (62 - 5 * q) / 3 = p by omega] at h
    exact h (by omega) hp
  · have test : ∀ x : Fin 32, 3 ≤ x.val → x.val.Prime →
        (163 - 5 * x.val) % 2 = 0 → ¬ ((163 - 5 * x.val) / 2).Prime := by decide
    have h := test ⟨q, by omega⟩ hql hq
    change (163 - 5 * q) % 2 = 0 → ¬ ((163 - 5 * q) / 2).Prime at h
    rw [show (163 - 5 * q) / 2 = p by omega] at h
    exact h (by omega) hp
