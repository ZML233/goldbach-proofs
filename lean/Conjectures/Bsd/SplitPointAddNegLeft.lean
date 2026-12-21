import Mathlib

theorem Conjectures.Bsd.SplitPointAddNegLeft : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P : E.Point), -P + P = 0) := by
  classical
  intro E _ P
  exact neg_add_cancel P
