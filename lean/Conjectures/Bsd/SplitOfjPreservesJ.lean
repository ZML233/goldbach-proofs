import Mathlib

theorem Conjectures.Bsd.SplitOfjPreservesJ : (by classical exact ∀ (j : ℚ), (WeierstrassCurve.ofJ j).j = j) := by
  intro j
  exact WeierstrassCurve.ofJ_j _
