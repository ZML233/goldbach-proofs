import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

theorem Conjectures.Bsd.SplitVariableChangeJ : (by classical exact ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ) [W.IsElliptic], (C • W).j = W.j) := by
  classical
  intro W C _
  exact WeierstrassCurve.variableChange_j (W := W) C
