import Mathlib

theorem Conjectures.AiFoundations.AttentionWeightedGap : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ i, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → w i = 0 → (∑ j, w j) = 1 →
    g ≤ D (Q i) (K i) - ∑ j, w j * D (Q i) (K j)) := by
  intro n d hn hd Q K g D hQ hK h i w hw hi hs
  have a : ∑ j, w j * g ≤ ∑ j, w j * (D (Q i) (K i) - D (Q i) (K j)) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : i = j
    · subst j; simp [hi]
    exact mul_le_mul_of_nonneg_left (h i j e) (hw j)
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] using a
