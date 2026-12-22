import Mathlib

theorem Conjectures.Bsd.ClosureIwDicePadicIndependent : (by classical exact ∀ {p : ℕ} [Fact p.Prime] {H : Type*} [AddCommGroup H] [Module ℤ_[p] H] {ι κ : Type*} [Fintype ι] [LinearOrder κ] {M : Submodule ℤ_[p] H} (w : ι → κ) (t : ι → Module.End ℤ_[p] H), (∀ i, ∃ x ∈ M, t i x ≠ 0 ∧ (∀ j, w i ≤ w j → i ≠ j → t j x = 0)) → ∃ s : Finset H, s.card = p ^ Fintype.card ι ∧ (∀ x ∈ s, x ∈ M)) := by
  classical
  intro p _ H _ _ ι κ _ _ M w t detect
  choose x xm nz van using detect
  let f : (ι → ZMod p) → H := fun a => ∑ i, ((a i).val : ℤ_[p]) • x i
  have inj : Function.Injective f := by
    intro a b he
    by_contra neq
    let S := Finset.univ.filter fun i => a i ≠ b i
    obtain ⟨k,hk⟩ := Function.ne_iff.mp neq
    obtain ⟨j,hj,top⟩ := S.exists_max_image w
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have unit : IsUnit (((a j).val : ℤ_[p]) - (b j).val) := by
      by_contra e
      change (((a j).val : ℤ_[p]) - (b j).val) ∈ nonunits ℤ_[p] at e
      rw [← IsLocalRing.mem_maximalIdeal,← PadicInt.ker_toZMod,
        RingHom.mem_ker, map_sub,map_natCast,map_natCast,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_eq_zero] at e
      exact (Finset.mem_filter.mp hj).2 e
    have zero := congrArg (t j) (sub_eq_zero.mpr he)
    unfold f at zero
    rw [← Finset.sum_sub_distrib,map_sum,map_zero,Finset.sum_eq_single j] at zero
    · rw [← sub_smul,map_smul] at zero
      exact nz j (unit.smul_eq_zero.mp zero)
    · intro i hi hij
      by_cases e : a i = b i
      · simp [e]
      rw [← sub_smul,map_smul,van i j (top i (Finset.mem_filter.mpr ⟨hi,e⟩)) hij,smul_zero]
    · simp
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun,ZMod.card]
  · intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact M.sum_mem fun i _ => M.smul_mem _ (xm i)
