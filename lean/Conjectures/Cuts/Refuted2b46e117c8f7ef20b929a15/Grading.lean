import Mathlib

namespace GradingCounter
open Polynomial

variable {A : Type} [CommRing A] [Algebra ℂ A]

private def piece (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) (i : ℤ) :
    Submodule ℂ (MvPolynomial (Fin 5) ℂ) :=
  ⟨⟨⟨{x | ∀ k : ℕ, (k : ℤ) ≠ i → (e.symm x).coeff k = 0}, by
        intro x y hx hy k hk
        rw [map_add, coeff_add, hx k hk, hy k hk, zero_add]⟩,
      by intro k _; simp⟩, by
    intro c x hx k hk
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, hx k hk, smul_zero]⟩

private theorem piece_internal (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :
    DirectSum.IsInternal (piece e) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro i
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    apply e.symm.injective
    rw [map_zero]
    ext k
    rw [coeff_zero]
    by_cases hki : (k : ℤ) = i
    · subst i
      let K : Submodule ℂ (MvPolynomial (Fin 5) ℂ) :=
        ⟨⟨⟨{y | (e.symm y).coeff k = 0}, by
              intro y z hy hz
              simp only [Set.mem_ofPred_eq] at hy hz ⊢
              rw [map_add, coeff_add, hy, hz, zero_add]⟩, by simp⟩, by
          intro c y hy
          simp only [Set.mem_ofPred_eq] at hy ⊢
          rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, hy, smul_zero]⟩
      have hle : (⨆ j, ⨆ (_ : j ≠ (k : ℤ)), piece e j) ≤ K := by
        refine iSup_le fun j => iSup_le fun hj y hy => ?_
        exact hy k (Ne.symm hj)
      exact hle hx'
    · exact hx k hki
  · apply top_unique
    intro x hx
    clear hx
    obtain ⟨p, rfl⟩ := e.surjective x
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | monomial n a =>
      apply (le_iSup (piece e) (n : ℤ) : piece e n ≤ _)
      intro k hk
      have hkn : n ≠ k := by omega
      rw [AlgEquiv.symm_apply_apply, coeff_monomial_of_ne _ (Ne.symm hkn)]

private theorem piece_monoid (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :
    SetLike.GradedMonoid (piece e) :=
  { one_mem := by
      intro k hk
      have h : k ≠ 0 := by omega
      simp [coeff_one, h]
    mul_mem := by
      intro i j x y hx hy k hk
      rw [map_mul, coeff_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
      by_cases hi : (u.1 : ℤ) = i
      · rw [hy u.2 (by omega), mul_zero]
      · rw [hx u.1 hi, zero_mul] }

theorem get_generators (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ)
    (h : ∀ (B : ℤ → Submodule ℂ (MvPolynomial (Fin 5) ℂ)) [GradedAlgebra B],
      ∃ y : Fin 5 → MvPolynomial (Fin 5) ℂ, (∀ i, SetLike.IsHomogeneousElem B (y i)) ∧
        Algebra.adjoin ℂ (Set.range y) = ⊤) :
    ∃ y : Fin 5 → Polynomial A,
      (∀ i, y i = Polynomial.C ((y i).coeff 0) ∨ (y i).coeff 0 = 0) ∧
      Algebra.adjoin ℂ (Set.range y) = ⊤ := by
  classical
  let _ := piece_monoid e
  let _ := (piece_internal e).gradedAlgebra
  obtain ⟨y, hy, ht⟩ := h (piece e)
  refine ⟨fun i => e.symm (y i), ?_, ?_⟩
  · intro i
    obtain ⟨m, hm⟩ := hy i
    by_cases h0 : m = 0
    · left
      ext k
      by_cases hk : k = 0
      · simp [hk]
      · rw [coeff_C, ite_eq_right hk, hm k (by omega)]
    · exact Or.inr (hm 0 (by omega))
  · let S := Algebra.adjoin ℂ (Set.range (fun i => e.symm (y i)))
    have hle : Algebra.adjoin ℂ (Set.range y) ≤ S.comap e.symm.toAlgHom := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin (R := ℂ) (s := Set.range (fun j => e.symm (y j))) ⟨i, rfl⟩
    rw [ht] at hle
    apply top_unique
    intro p _
    obtain ⟨x, rfl⟩ := e.symm.surjective p
    exact hle (show x ∈ (⊤ : Subalgebra ℂ _) from trivial)

end GradingCounter
