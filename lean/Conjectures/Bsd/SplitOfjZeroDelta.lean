import Mathlib

theorem Conjectures.Bsd.SplitOfjZeroDelta : (by classical exact (WeierstrassCurve.ofJ0 ℚ).Δ = -27) := by
  intros
  rw [WeierstrassCurve.ofJ0_Δ] <;> ring
