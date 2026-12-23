import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic


theorem Conjectures.CenterManuscripts.TorsionColumnSelection : (by
  classical
  exact ∀ (I V : Type) [Fintype I] [AddCommGroup V] [Module ℂ V] (F : I → V →ₗ[ℂ] V) (L : Submodule ℂ V) [FiniteDimensional ℂ L], Module.finrank ℂ L = 1 → (∀ i, LinearMap.range (F i) ≤ L) → (∃ x : I → V, (∑ i, F i (x i)) ≠ 0) → ∃ i, Module.finrank ℂ (LinearMap.range (F i)) = 1) := by
  classical
  intro I V _ _ _ F L _ hL hFL hsum
  obtain ⟨x, hx⟩ := hsum
  obtain ⟨i, hi⟩ : ∃ i, F i (x i) ≠ 0 := by
    by_contra! hz
    exact hx (Finset.sum_eq_zero fun i _ => hz i)
  refine ⟨i, le_antisymm ((Submodule.finrank_mono (hFL i)).trans (le_of_eq hL)) ?_⟩
  letI : Module.Finite ℂ (LinearMap.range (F i)) :=
    Module.Finite.of_injective (Submodule.inclusion (hFL i)) (Submodule.inclusion_injective _)
  apply Submodule.one_le_finrank_iff.mpr
  intro h
  have hm : F i (x i) ∈ LinearMap.range (F i) := ⟨x i, rfl⟩
  exact hi (by simpa [h] using hm)
