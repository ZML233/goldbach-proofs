import Mathlib

theorem Conjectures.Bsd.SplitExistsShortModel : (by classical exact ∀ (W : WeierstrassCurve ℚ), ∃ C : WeierstrassCurve.VariableChange ℚ, (C • W).IsShortNF) := by
  intro W
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  letI : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  exact W.exists_variableChange_isShortNF
