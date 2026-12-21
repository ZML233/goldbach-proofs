import Mathlib

theorem Conjectures.Bsd.SplitPointAddZeroRight : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P : E.Point), P + 0 = P) := by
  classical
  intro E _ P
  exact add_zero P
