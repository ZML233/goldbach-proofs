import Mathlib

theorem Conjectures.Bsd.SplitOfj1728Delta : (by classical exact (WeierstrassCurve.ofJ1728 ℚ).Δ = -64) := by
  intros
  rw [WeierstrassCurve.ofJ1728_Δ] <;> ring
