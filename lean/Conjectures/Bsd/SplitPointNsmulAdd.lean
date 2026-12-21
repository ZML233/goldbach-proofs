import Mathlib

theorem Conjectures.Bsd.SplitPointNsmulAdd : (by classical exact ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ) (P Q : E.Point), n • (P + Q) = n • P + n • Q) := by
  classical
  intro E _ n P Q
  exact nsmul_add P Q n
