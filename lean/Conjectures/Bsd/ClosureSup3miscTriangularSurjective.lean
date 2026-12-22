import Mathlib

theorem Conjectures.Bsd.ClosureSup3miscTriangularSurjective : (by classical exact ∀ {K : Type*} [Field K] {M ι α : Type*} [AddCommGroup M] [Module K M] [Finite ι] [LinearOrder α] (φ : M →ₗ[K] (ι → K)) (d : ι → α), (∀ i, ∃ x, φ x i ≠ 0 ∧ ∀ j, j ≠ i → d j ≤ d i → φ x j = 0) → Function.Surjective φ) := by
  classical
  intro K _ M ι α _ _ _ _ φ d h y
  letI := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ x : M, ∀ i ∈ s, φ x i = y i := by
    refine Finset.strongInductionOn s ?_
    intro s ih
    by_cases he : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_max_image d he
      obtain ⟨z,hz,hz'⟩ := h i
      obtain ⟨x,hx⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
      refine ⟨x + ((y i - φ x i) / φ z i) • z, ?_⟩
      intro j hj
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases e : j = i
      · subst j; rw [div_mul_cancel₀ _ hz]; abel
      · rw [hz' j e (hm j hj),mul_zero,add_zero]
        exact hx j (Finset.mem_erase.mpr ⟨e,hj⟩)
    exact ⟨0,fun i hi => False.elim (he ⟨i,hi⟩)⟩
  obtain ⟨x,hx⟩ := aux Finset.univ
  exact ⟨x,funext fun i => hx i (Finset.mem_univ i)⟩
