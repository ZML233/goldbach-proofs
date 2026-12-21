import Mathlib
theorem Conjectures.Bsd.SplitWeierstrassDiscNeZero : (by classical exact ∀ (W : WeierstrassCurve ℚ), W.IsElliptic → W.Δ ≠ 0) := by
  intro W h
  exact W.isUnit_Δ.ne_zero
