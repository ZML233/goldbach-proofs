import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz53mAdaptive : (by
  classical
  exact
    ∀ (R S T : Finset ℕ) (p q : ℕ → ℝ) (x d : ℕ → ℕ → ℝ)
        (y : ℕ → ℕ → ℕ → ℝ) (k : ℕ → ℕ) (B : ℝ) (h : T.Nonempty),
      (∀ r ∈ R, 0 ≤ p r ∧ k r ∈ T ∧ ∀ t ∈ T, x r t ≤ x r (k r)) →
      (∑ r ∈ R, p r) = 1 → (∀ s ∈ S, 0 ≤ q s) → (∑ s ∈ S, q s) = 1 →
      (∀ r ∈ R, ∀ t ∈ T, (∑ s ∈ S, q s * y s r t) = x r t + d r t) →
      (∀ s ∈ S, (∑ r ∈ R, p r * T.sup' h (y s r)) ≤ B) →
      (∑ r ∈ R, p r * T.sup' h (x r)) + (∑ r ∈ R, p r * d r (k r)) ≤ B) := by
  classical
  intro R S T p q x d y k B h hr hp hs hq he hb
  have hx (r) (hrr : r ∈ R) : T.sup' h (x r) = x r (k r) :=
    le_antisymm (sup'_le _ _ (hr r hrr).2.2) (le_sup' (x r) (hr r hrr).2.1)
  calc
    _ = ∑ r ∈ R, p r * ∑ s ∈ S, q s * y s r (k r) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r hrr
      rw [hx _ hrr,he r hrr _ (hr r hrr).2.1,mul_add]
    _ ≤ ∑ s ∈ S, q s * ∑ r ∈ R, p r * T.sup' h (y s r) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum (fun s hss => sum_le_sum (fun r hrr => ?_))
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_sup' (y s r) (hr r hrr).2.1) (hr r hrr).1) (hs s hss)
    _ ≤ ∑ s ∈ S, q s * B :=
      sum_le_sum (fun s hss => mul_le_mul_of_nonneg_left (hb s hss) (hs s hss))
    _ = B := by rw [← sum_mul,hq,one_mul]
