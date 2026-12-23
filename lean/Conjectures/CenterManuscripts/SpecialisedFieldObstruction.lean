import Mathlib

theorem Conjectures.CenterManuscripts.SpecialisedFieldObstruction : (by
  classical
  exact ∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K], 2 ≤ Module.finrank ℚ K → IsEmpty (K →ₐ[ℚ] ℚ)) := by
  intro K _ _ _ hdim
  constructor
  intro f
  have hinj : Function.Injective f := f.injective
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hinj
  rw [Module.finrank_self] at hle
  omega
