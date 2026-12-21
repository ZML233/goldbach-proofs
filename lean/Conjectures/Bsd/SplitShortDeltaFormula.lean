import Mathlib

theorem Conjectures.Bsd.SplitShortDeltaFormula : (by classical exact ∀ (W : WeierstrassCurve ℚ) [W.IsShortNF], W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by
  intro W _
  rw [WeierstrassCurve.Δ_of_isShortNF] <;> ring
