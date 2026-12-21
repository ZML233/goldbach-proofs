import Mathlib

theorem Conjectures.Bsd.SplitVariableChangeDelta : (by classical exact ∀ (W : WeierstrassCurve ℚ) (C : WeierstrassCurve.VariableChange ℚ), (C • W).Δ = (C.u⁻¹ : ℚ) ^ 12 * W.Δ) := by
  intro W C
  rw [W.variableChange_Δ, Units.val_inv_eq_inv_val]
