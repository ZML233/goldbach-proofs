import Mathlib

theorem Conjectures.Bsd.SplitPointSubEqAddNeg : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P Q : E.Point), P - Q = P + -Q) := by
  classical
  intro E _ P Q
  exact sub_eq_add_neg P Q
