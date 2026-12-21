import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitOfj1728Agrees : (by classical exact (WeierstrassCurve.ofJ (1728 : ℚ)) = WeierstrassCurve.ofJ1728 ℚ) := by
  exact WeierstrassCurve.ofJ_1728_of_two_ne_zero (by norm_num)
