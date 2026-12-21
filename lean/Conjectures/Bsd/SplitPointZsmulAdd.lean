import Mathlib

theorem Conjectures.Bsd.SplitPointZsmulAdd : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℤ) (P Q : E.Point), n • (P + Q) = n • P + n • Q) := by
  intro E _ n P Q
  exact zsmul_add P Q n
