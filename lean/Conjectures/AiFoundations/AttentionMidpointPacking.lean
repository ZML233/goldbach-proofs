import Mathlib

theorem Conjectures.AiFoundations.AttentionMidpointPacking : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ i j, i ≠ j →
    2*g ≤ ∑ l, ((Q i l + K i l)/2 - (Q j l + K j l)/2)^2) := by
  intro n d hn hd Q K g D hQ hK h i j hij
  have a := h i j hij
  have b := h j i (Ne.symm hij)
  dsimp [D] at a b
  have e : (∑ l, Q i l * K i l) - (∑ l, Q i l * K j l) +
      ((∑ l, Q j l * K j l) - ∑ l, Q j l * K i l) ≤
      ∑ l, ((Q i l + K i l)/2 - (Q j l + K j l)/2)^2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    nlinarith [sq_nonneg (Q i l - Q j l - (K i l - K j l))]
  linarith
