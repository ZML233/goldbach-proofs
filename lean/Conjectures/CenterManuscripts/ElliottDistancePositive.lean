import Mathlib

theorem Conjectures.CenterManuscripts.ElliottDistancePositive : (by
  classical
  exact ∀ (P : Finset ℕ) (f u : ℕ → ℂ), (∀ p ∈ P, ‖f p‖ ≤ 1 ∧ ‖u p‖ ≤ 1) → 0 ≤ ∑ p ∈ P, (1-(f p * star (u p)).re)/(p:ℝ)) := by
  intro P f u H
  refine Finset.sum_nonneg ?_
  intro p hp
  obtain ⟨hf, hu⟩ := H p hp
  apply div_nonneg _ (Nat.cast_nonneg p)
  apply sub_nonneg.mpr
  calc
    _ ≤ ‖f p * star (u p)‖ := Complex.re_le_norm _
    _ = ‖f p‖ * ‖u p‖ := by rw [norm_mul, norm_star]
    _ ≤ 1 * 1 := mul_le_mul hf hu (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _
