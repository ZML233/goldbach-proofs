import Mathlib

theorem Conjectures.Bsd.SplitPointAddZeroLeft : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P : E.Point), 0 + P = P) := by
  classical
  intro E _ P
  exact zero_add P
