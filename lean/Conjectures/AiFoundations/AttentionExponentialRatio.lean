import Mathlib

theorem Conjectures.AiFoundations.AttentionExponentialRatio : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ t : ℝ, 0 ≤ t → ∀ i j, i ≠ j →
    Real.exp (t*D (Q i) (K j)) / Real.exp (t*D (Q i) (K i)) ≤ Real.exp (-t*g)) := by
  intro n d hn hd Q K g D hQ hK h t ht i j hij
  rw [← Real.exp_sub, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (h i j hij) ht]
