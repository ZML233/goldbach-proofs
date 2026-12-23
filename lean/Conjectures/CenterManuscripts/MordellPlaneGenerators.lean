import Mathlib

open IntermediateField
theorem Conjectures.CenterManuscripts.MordellPlaneGenerators : (by
  classical
  exact ∀ (K : Type) [Field K] [Algebra ℚ K] (x : K) [FiniteDimensional (IntermediateField.adjoin ℚ ({x} : Set K)) K], ∃ y : K, IntermediateField.adjoin ℚ ({x,y} : Set K) = ⊤ ∧ IsIntegral (IntermediateField.adjoin ℚ ({x} : Set K)) y) := by
  classical
  intro K _ _ x _
  obtain ⟨y,hy⟩ := Field.exists_primitive_element (adjoin ℚ ({x} : Set K)) K
  refine ⟨y,?_,IsIntegral.of_finite _ _⟩
  rw [← Set.singleton_union, ← adjoin_adjoin_left, hy]
  rfl
