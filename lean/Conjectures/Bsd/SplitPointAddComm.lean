import Mathlib

theorem Conjectures.Bsd.SplitPointAddComm : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (P Q : E.Point), P + Q = Q + P) := by
  intro E _ P Q
  exact add_comm P Q
