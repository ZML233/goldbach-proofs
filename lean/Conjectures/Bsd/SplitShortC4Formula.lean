import Mathlib

theorem Conjectures.Bsd.SplitShortC4Formula : (by classical exact ∀ (W : WeierstrassCurve ℚ) [W.IsShortNF], W.c₄ = -48 * W.a₄) := by
  intro W _
  rw [WeierstrassCurve.c₄_of_isShortNF] <;> ring
