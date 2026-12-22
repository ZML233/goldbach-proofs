import Mathlib

theorem Conjectures.Bsd.ClosureGaloisContinuousRes : (by classical exact ∀ {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (top : AlgebraicClosure K →ₐ[k] AlgebraicClosure L) (res : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)), (∀ (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (x : AlgebraicClosure K), top (res σ x) = σ (top x)) → Continuous res) := by
  classical
  intro k K L _ _ _ _ _ top res h
  apply continuous_of_continuousAt_one res (continuousAt_def.mpr _)
  intro S hS
  rw [map_one, krullTopology_mem_nhds_one_iff] at hS
  obtain ⟨E, hE, hSub⟩ := hS
  let b := Module.finBasis K E
  have H : ∀ᶠ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L in nhds 1,
      ∀ i, σ (top (b i : AlgebraicClosure K)) = top (b i : AlgebraicClosure K) := by
    rw [Filter.eventually_all]
    intro i
    exact (stabilizer_isOpen_of_isIntegral (K := L) (top (b i : AlgebraicClosure K))).mem_nhds
      (Subgroup.one_mem _)
  filter_upwards [H] with σ hσ
  apply hSub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let f : E →ₗ[K] AlgebraicClosure K := E.val.toLinearMap
  have heq : (res σ).toLinearEquiv.toLinearMap.comp f = f := by
    apply b.ext
    intro i
    apply top.injective
    exact (h σ (b i)).trans (hσ i)
  exact DFunLike.congr_fun heq (⟨x, hx⟩ : E)
