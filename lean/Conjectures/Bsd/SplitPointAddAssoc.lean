import Mathlib

theorem Conjectures.Bsd.SplitPointAddAssoc : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P Q R : E.Point), P + Q + R = P + (Q + R)) := by
  intro E _ P Q R
  exact add_assoc P Q R
