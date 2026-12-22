import Mathlib

theorem Conjectures.Bsd.ClosurePolarEvalMinorTest : (by classical exact ∀ {K : Type*} {ι : Type*} {σ : Type*} [Field K] [Fintype ι] [DecidableEq ι] (f : ι → σ → K), LinearIndependent K f ↔ (∃ x : ι → σ, (Matrix.of fun i j => f j (x i)).det ≠ 0)) := by
  intro K ι σ _ _ _ f
  constructor
  · intro h
    let r : σ → ι → K := fun s i => f i s
    obtain ⟨J,g,_,hs,hg⟩ := exists_linearIndependent' K r
    haveI : Finite J := hg.finite
    letI := Fintype.ofFinite J
    have hc : LinearIndependent K (fun i (j : J) => f i (g j)) := by
      rw [Fintype.linearIndependent_iff]
      intro w hw
      apply Fintype.linearIndependent_iff.mp h w
      let φ : (ι → K) →ₗ[K] K := ∑ i, w i • (LinearMap.proj i : (ι → K) →ₗ[K] K)
      have inc : Submodule.span K (Set.range (r ∘ g)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j,rfl⟩
        apply LinearMap.mem_ker.mpr
        simpa [φ,LinearMap.sum_apply,r,Finset.sum_apply] using congrFun hw j
      rw [hs] at inc
      funext s
      have hx := LinearMap.mem_ker.mp (inc (Submodule.subset_span (Set.mem_range_self s)))
      simpa [φ,LinearMap.sum_apply,r,Finset.sum_apply] using hx
    have card : Fintype.card ι = Fintype.card J := by
      exact le_antisymm (by simpa [Module.finrank_pi] using hc.fintype_card_le_finrank)
        (by simpa [Module.finrank_pi] using hg.fintype_card_le_finrank)
    let e := Fintype.equivOfCardEq card
    refine ⟨g ∘ e,?_⟩
    apply IsUnit.ne_zero
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
    exact hg.comp e e.injective
  · rintro ⟨x,hx⟩
    apply LinearIndependent.of_comp (LinearMap.funLeft K K x)
    exact Matrix.linearIndependent_cols_of_det_ne_zero hx
