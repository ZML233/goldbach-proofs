import Mathlib

open MvPolynomial
theorem Conjectures.CenterManuscripts.GeometricFiniteSystem : (by
  classical
  exact ∀ (V : Type) (S : Finset (MvPolynomial V ℚ)), (Ideal.span (S : Set (MvPolynomial V ℚ)) ≠ ⊤ ↔ (∃ x : V → AlgebraicClosure ℚ, ∀ f ∈ S, MvPolynomial.aeval x f = 0))) := by
  classical
  intro V S
  let K := AlgebraicClosure ℚ
  let I := Ideal.span (S : Set (MvPolynomial V ℚ))
  constructor
  · intro hi
    let W := S.biUnion vars
    let ρ : ↥W → V := Subtype.val
    let J := Ideal.comap (rename (R := ℚ) ρ) I
    have hj : J ≠ ⊤ := Ideal.comap_ne_top _ hi
    obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal J hj
    obtain ⟨y,ey⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    let x : V → K := fun i => if h : i ∈ W then y ⟨i,h⟩ else 0
    have ex : x ∘ ρ = y := by
      funext i
      simp [x,ρ]
    refine ⟨x,?_⟩
    intro f hf
    obtain ⟨q,hq⟩ := exists_rename_eq_of_vars_subset_range f ρ Subtype.val_injective
      (fun i hi => ⟨⟨i,Finset.mem_biUnion.mpr ⟨f,hf,hi⟩⟩,rfl⟩)
    have hmem : q ∈ M := le (show rename ρ q ∈ I from hq.symm ▸
      (show f ∈ I from Ideal.subset_span hf))
    rw [ey,mem_vanishingIdeal_singleton_iff] at hmem
    rw [← hq,aeval_rename,ex]
    exact hmem
  · rintro ⟨x,hx⟩ he
    have h : x ∈ zeroLocus K I := by
      rw [show I = Ideal.span (S : Set (MvPolynomial V ℚ)) from rfl,zeroLocus_span]
      exact hx
    change I = ⊤ at he
    rw [he,zeroLocus_top] at h
    exact h
