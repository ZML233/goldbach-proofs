import Mathlib

theorem Conjectures.CenterManuscripts.TorsionLineRange : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) (L : Submodule ℂ V) [FiniteDimensional ℂ L], Module.finrank ℂ L = 1 → LinearMap.range f ≤ L → f ≠ 0 → LinearMap.range f = L) := by
  intro V _ _ f L _ hL hsub hf
  have nonzero : ∃ v : V, f v ≠ 0 := by
    by_contra! h
    apply hf
    exact LinearMap.ext (fun v => h v)
  obtain ⟨v, hv⟩ := nonzero
  letI : FiniteDimensional ℂ (LinearMap.range f) :=
    Submodule.finiteDimensional_of_le hsub
  apply Submodule.eq_of_le_of_finrank_le hsub
  rw [hL]
  change 0 < Module.finrank ℂ (LinearMap.range f)
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨f v, ⟨v, rfl⟩⟩, ?_⟩
  exact fun h => hv (congrArg (fun w : LinearMap.range f => (w : V)) h)
