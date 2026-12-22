import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
theorem Conjectures.Bsd.ClosureCoordinatesOfSeparating : (by classical exact ∀ {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ℓ : ι → Module.Dual k W), (∀ w : W, (∀ i, ℓ i w = 0) → w = 0) → ∀ {s₀ : Set ι}, LinearIndepOn k ℓ s₀ → ∃ s : Set ι, s.Finite ∧ s₀ ⊆ s ∧ ∃ b : Module.Basis s k W, ∀ (w : W) (i : s), b.repr w i = ℓ i.val w) := by
  classical
  intro k W ι _ _ _ _ ℓ hsep s₀ h
  have ht : Submodule.span k (Set.range ℓ) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hsep z) hz)
    exact ⟨ℓ i, Set.mem_range_self i, hi⟩
  let s := h.extend (Set.subset_univ _)
  let v := fun i : s => ℓ i.val
  have hv : LinearIndependent k v := h.linearIndepOn_extend (Set.subset_univ _)
  have hs : Submodule.span k (Set.range v) = ⊤ := by
    have he : Set.range v = ℓ '' s := by
      ext g
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,rfl⟩
    rw [he, h.span_image_extend_eq_span_image (Set.subset_univ _),Set.image_univ,ht]
  let B := Module.Basis.mk hv (le_of_eq hs.symm)
  letI : Finite s := Module.Finite.finite_basis B
  refine ⟨s, Set.finite_coe_iff.mp inferInstance, h.subset_extend (Set.subset_univ _),
    B.dualBasis.map (Module.evalEquiv k W).symm, ?_⟩
  intro w i
  change B.dualBasis.repr (Module.evalEquiv k W w) i = _
  rw [Module.Basis.dualBasis_repr, Module.evalEquiv_apply, Module.Dual.eval_apply]
  exact congrArg (fun g : Module.Dual k W => g w) (Module.Basis.mk_apply hv (le_of_eq hs.symm) i)
