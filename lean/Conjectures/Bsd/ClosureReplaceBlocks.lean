import Mathlib

open AlgebraicIndependent in
theorem Conjectures.Bsd.ClosureReplaceBlocks : (by classical exact ∀ {F : Type*} {E : Type*} [Field F] [Field E] [Algebra F E] {I : Type*} {a b : I → E}, AlgebraicIndependent F a → (∀ s : Set I, s.Finite → ∃ t : Set I, s ⊆ t ∧ t.Finite ∧ ∀ i ∈ t, IsAlgebraic (IntermediateField.adjoin F (b '' t)) (a i)) → AlgebraicIndependent F b) := by
  classical
  intro F E _ _ _ I a b ha h
  apply algebraicIndependent_of_finite_type
  intro s hs
  obtain ⟨t,hst,ht,halg⟩ := h s hs
  let M := matroid F E
  have hi : M.Indep (a '' t) := by
    rw [Set.image_eq_range]
    exact matroid_indep_iff.mpr (ha.comp (fun i : t => (i : I)) Subtype.val_injective).to_subtype_range
  have hc : a '' t ⊆ M.closure (b '' t) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i,hi,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp (halg i hi))
  have hle := M.eRk_mono hc
  rw [M.eRk_closure_eq, hi.eRk_eq_encard, ha.injective.injOn.encard_image] at hle
  have eq := le_antisymm (Set.encard_image_le b t) (hle.trans (M.eRk_le_encard _))
  have hb : M.Indep (b '' t) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (ht.image _)).mpr
      (le_antisymm (M.eRk_le_encard _) (eq.trans_le hle))
  have hf : AlgebraicIndepOn F b t := by
    apply AlgebraicIndependent.of_subtype_range (Set.injOn_iff_injective.mp
      (ht.injOn_of_encard_image_eq eq))
    rw [Set.image_eq_range] at hb
    exact matroid_indep_iff.mp hb
  exact hf.mono hst
