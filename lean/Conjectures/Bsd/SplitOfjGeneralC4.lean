import Mathlib

theorem Conjectures.Bsd.SplitOfjGeneralC4 : (by classical exact ∀ (j : ℚ), (WeierstrassCurve.ofJNe0Or1728 j).c₄ = j * (j - 1728) ^ 3) := by
  intros
  rw [WeierstrassCurve.ofJNe0Or1728_c₄] <;> ring
