import Mathlib

theorem Conjectures.Bsd.SplitWeierstrassJDeltaC4 : (by classical exact ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], W.j * W.Δ = W.c₄ ^ 3) := by
  intro W _
  rw [W.j_eq, mul_right_comm, inv_mul_cancel₀ W.isUnit_Δ.ne_zero, one_mul]
