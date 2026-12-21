import Mathlib

theorem Conjectures.Bsd.SplitPointNegNeg : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P : E.Point), -(-P) = P) := by
  classical
  intro E _ P
  exact neg_neg P
