import Mathlib

theorem Conjectures.Bsd.SplitOfjZeroAgrees : (by classical exact (WeierstrassCurve.ofJ (0 : ℚ)) = WeierstrassCurve.ofJ0 ℚ) := by
  classical
  simp [WeierstrassCurve.ofJ]
