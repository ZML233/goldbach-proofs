import Mathlib

theorem Conjectures.Bsd.SplitOfj1728C4 : (by classical exact (WeierstrassCurve.ofJ1728 ℚ).c₄ = -48) := by
  intros
  rw [WeierstrassCurve.ofJ1728_c₄] <;> ring
