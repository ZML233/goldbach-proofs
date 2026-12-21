import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

theorem Conjectures.Bsd.SplitTateShafarevichMemIff : (by classical exact ∀ {K : Type} [Field K] {V : Type} (f : V → Type) [∀ v, Field (f v)] [∀ v, Algebra K (f v)] (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) (x : ↑(continuousCohomology n A).toModuleCat), x ∈ ContinuousCohomology.tateShafarevich f A n ↔ ∀ v : V, (ContinuousCohomology.map (X := A) (Y := TopRep.res (↑(Field.absoluteGaloisGroup.map (algebraMap K (f v))) : Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A) (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (CategoryTheory.CategoryStruct.id (TopRep.res (↑(Field.absoluteGaloisGroup.map (algebraMap K (f v))) : Field.absoluteGaloisGroup (f v) →* Field.absoluteGaloisGroup K) A)) n).hom x = 0) := by
  classical
  intro K _ V f _ _ A n x
  exact ContinuousCohomology.mem_tateShafarevich (f := f) (A := A) (n := n) x
