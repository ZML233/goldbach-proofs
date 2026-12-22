import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem Conjectures.Bsd.PortShaCyclesInclusion : (by
  classical
  exact ∀ C : CochainComplex (TopModuleCat ℤ) ℕ, Function.Injective (C.iCycles 1).hom) := by
  intro C
  let S := C.sc 1
  let e := S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
  change Function.Injective S.iCycles.hom
  have he : e.inv ≫ TopModuleCat.kerι S.g = S.iCycles :=
    S.isoCyclesOfIsLimit_inv_ι (TopModuleCat.isLimitKer S.g)
  rw [← he]
  intro x y h
  have eq : e.inv x = e.inv y := Subtype.ext h
  simpa using congrArg (fun z => e.hom z) eq
