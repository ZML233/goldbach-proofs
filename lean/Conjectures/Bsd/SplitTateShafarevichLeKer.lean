import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.NumberTheory.LSeries.Linearity

open scoped ENat

theorem Conjectures.Bsd.SplitTateShafarevichLeKer : (by classical exact ∀ {K : Type} [Field K] {V : Type} (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)] (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) (v : V), ContinuousCohomology.tateShafarevich f A n ≤ ((ContinuousCohomology.map (X := A) (Y := TopRep.res (↑(Field.absoluteGaloisGroup.map (algebraMap K (f v))) : Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A) (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (CategoryTheory.CategoryStruct.id (TopRep.res (↑(Field.absoluteGaloisGroup.map (algebraMap K (f v))) : Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A)) n)).hom.toAddMonoidHom.ker) := by
  intro K _ V f _ _ A n v
  rw [ContinuousCohomology.tateShafarevich_eq_iInf]
  exact iInf_le _ v
