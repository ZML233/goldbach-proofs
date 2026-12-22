import Mathlib

theorem Conjectures.Bsd.ClosureExistsPivots : (by classical exact ∀ {k : Type*} {V : Type*} {ι : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (coord : ι → Module.Dual k V), (∀ (v : V), (∀ (i : ι), (coord i) v = 0) → v = 0) → ∃ (pivot : Fin (Module.finrank k V) → ι) (e : V ≃ₗ[k] (Fin (Module.finrank k V) → k)), ∀ (v : V) (i : Fin (Module.finrank k V)), e v i = (coord (pivot i)) v) := by
  classical
  intro k V ι _ _ _ _ coord h
  have hs : Submodule.span k (Set.range coord) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra! hn
    exact hv (h v fun i => hn _ ⟨i,rfl⟩)
  obtain ⟨κ,a,_,h1,h2⟩ := exists_linearIndependent' k coord
  let b := Module.Basis.mk h2 (h1.trans hs).ge
  let t := b.indexEquiv (Module.finBasis k V).dualBasis
  let B := b.reindex t
  refine ⟨a ∘ t.symm,(Module.evalEquiv k V).trans B.dualBasis.equivFun,?_⟩
  intro v i
  rw [LinearEquiv.trans_apply,Module.Basis.dualBasis_equivFun]
  change (B i) v = _
  rw [show B i = b (t.symm i) from b.reindex_apply t i]
  simp [b]
