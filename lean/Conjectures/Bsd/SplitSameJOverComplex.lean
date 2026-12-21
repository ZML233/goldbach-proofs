import Mathlib

theorem Conjectures.Bsd.SplitSameJOverComplex : (by classical exact ∀ (E E' : WeierstrassCurve ℂ) [E.IsElliptic] [E'.IsElliptic], E.j = E'.j → ∃ C : WeierstrassCurve.VariableChange ℂ, C • E = E') := by
  classical
  intro E E' _ _ h
  exact WeierstrassCurve.exists_variableChange_of_j_eq E E' h
