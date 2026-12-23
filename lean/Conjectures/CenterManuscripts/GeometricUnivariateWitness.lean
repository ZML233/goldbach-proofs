import Mathlib

namespace GeometricSystems
open MvPolynomial
private theorem geo4 : (by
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

end GeometricSystems
open MvPolynomial GeometricSystems
theorem Conjectures.CenterManuscripts.GeometricUnivariateWitness : (by
  classical
  exact ∀ (V : Type) (S : Finset (MvPolynomial V ℚ)), (Ideal.span (S : Set (MvPolynomial V ℚ)) ≠ ⊤ ↔ ∃ (m : Polynomial ℚ) (u : V → Polynomial ℚ), 0 < m.natDegree ∧ (Function.support u).Finite ∧ ∀ f ∈ S, m ∣ MvPolynomial.aeval u f)) := by
  classical
  intro V S
  let K := AlgebraicClosure ℚ
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (geo4 V S).mp h
    let W := S.biUnion vars
    let A := W.image x
    let E := IntermediateField.adjoin ℚ (A : Set K)
    let pb := Field.powerBasisOfFiniteOfSeparable ℚ E
    let α : K := pb.gen.val
    have repr (i : V) : ∃ g : Polynomial ℚ,
        (i ∈ W → Polynomial.aeval α g = x i) ∧ (i ∉ W → g = 0) := by
      by_cases hi : i ∈ W
      · have hm : x i ∈ E := IntermediateField.subset_adjoin ℚ _
          (show x i ∈ A from Finset.mem_image.mpr ⟨i,hi,rfl⟩)
        obtain ⟨g,hg⟩ := pb.exists_eq_aeval' ⟨x i,hm⟩
        refine ⟨g,fun _ => ?_,fun hn => (hn hi).elim⟩
        have t := congrArg E.val hg
        rw [← Polynomial.aeval_algHom_apply] at t
        exact t.symm
      exact ⟨0,fun e => (hi e).elim,fun _ => rfl⟩
    choose u hu hz using repr
    have int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral _
    refine ⟨minpoly ℚ α,u,minpoly.natDegree_pos int,
      W.finite_toSet.subset (fun i hi => Classical.byContradiction fun hn => hi (hz i hn)),?_⟩
    intro f hf
    apply minpoly.dvd ℚ α
    rw [MvPolynomial.comp_aeval_apply]
    let ρ : ↥W → V := Subtype.val
    obtain ⟨q,hq⟩ := exists_rename_eq_of_vars_subset_range f ρ Subtype.val_injective
      (fun i hi => ⟨⟨i,Finset.mem_biUnion.mpr ⟨f,hf,hi⟩⟩,rfl⟩)
    have same : (fun i => Polynomial.aeval α (u i)) ∘ ρ = x ∘ ρ :=
      funext (fun i => hu i i.property)
    rw [← hq,aeval_rename,same,← aeval_rename,hq]
    exact hx f hf
  · rintro ⟨m,u,hm,_,hu⟩ he
    let J := Ideal.span ({m} : Set (Polynomial ℚ))
    have nj : J ≠ ⊤ := fun e =>
      Polynomial.not_isUnit_of_natDegree_pos _ hm (Ideal.span_singleton_eq_top.mp e)
    have le : Ideal.span (S : Set (MvPolynomial V ℚ)) ≤ Ideal.comap (aeval u) J :=
      Ideal.span_le.mpr fun f hf => Ideal.mem_span_singleton.mpr (hu f hf)
    exact Ideal.comap_ne_top _ nj (top_unique (he ▸ le))
