import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitShortJZeroIff : (by classical exact ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsShortNF], (W.j = 0 ↔ W.a₄ = 0)) := by
  exact by
    intro W h hW
    rw [WeierstrassCurve.j_eq_zero_iff, WeierstrassCurve.c₄_of_isShortNF, mul_eq_zero]
    norm_num
