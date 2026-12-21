import Mathlib

theorem Conjectures.Bsd.SplitOfjZeroC4 : (by classical exact (WeierstrassCurve.ofJ0 ℚ).c₄ = 0) := by
  intros
  rw [WeierstrassCurve.ofJ0_c₄] <;> ring
