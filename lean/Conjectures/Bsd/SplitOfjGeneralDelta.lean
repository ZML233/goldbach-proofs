import Mathlib

theorem Conjectures.Bsd.SplitOfjGeneralDelta : (by classical exact ∀ (j : ℚ), (WeierstrassCurve.ofJNe0Or1728 j).Δ = j ^ 2 * (j - 1728) ^ 9) := by
  intros
  rw [WeierstrassCurve.ofJNe0Or1728_Δ] <;> ring
