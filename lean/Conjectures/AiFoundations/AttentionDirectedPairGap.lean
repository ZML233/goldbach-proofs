import Mathlib

theorem Conjectures.AiFoundations.AttentionDirectedPairGap : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ i j, i ≠ j → 2*g ≤ D (Q i - Q j) (K i - K j)) := by
  intro n d hn hd Q K g D hQ hK h i j hij
  have a := h i j hij
  have b := h j i (Ne.symm hij)
  dsimp [D] at *
  simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  linarith
