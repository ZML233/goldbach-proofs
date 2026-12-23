import Mathlib

theorem Conjectures.CenterManuscripts.OrbitDualCoefficient : (by
  classical
  exact ∀ (I V : Type) [Fintype I] [AddCommGroup V] [Module ℂ V] (v : I → V) (i : I) (a : I → ℂ), LinearIndependent ℂ v → ∃ f : V →ₗ[ℂ] ℂ, (∀ j, f (v j) = if j = i then 1 else 0) ∧ f (∑ j, a j • v j) = a i) := by
  intro I V _ _ _ v i a hv
  classical
  let T := Finsupp.linearCombination ℂ v
  have hi : Function.Injective T := hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr hi)
  let f : V →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp g
  have hf : ∀ j, f (v j) = if j = i then 1 else 0 := by
    intro j
    have h := LinearMap.congr_fun hg (Finsupp.single j 1)
    change g (T (Finsupp.single j 1)) = Finsupp.single j 1 at h
    simp [T] at h
    change g (v j) i = _
    rw [h, Finsupp.single_apply]
  refine ⟨f, hf, ?_⟩
  simp [map_sum, hf]
