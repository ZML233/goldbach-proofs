import Mathlib

theorem Conjectures.Bsd.SplitPointAddNegRight : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P : E.Point), P + -P = 0) := by
  classical
  intro E _ P
  exact add_neg_cancel P
