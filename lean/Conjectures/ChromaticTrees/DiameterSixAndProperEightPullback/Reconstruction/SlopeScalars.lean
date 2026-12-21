module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeRootPolynomial
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision

section

public section

namespace DiameterSix.Slope
open Polynomial
open scoped Polynomial
noncomputable section


theorem exists_split_extension (n : ℕ) {F : Type} [Field F] (q : F[X])
    (degree : q.natDegree = n) :
    ∃ (E : Type) (_ : Field E) (e : F →+* E), (q.map e).Splits := by
  induction n generalizing F with
  | zero =>
      exact ⟨F, inferInstance, RingHom.id _, Splits.of_degree_le_one (degree_map_le.trans
        (degree_le_natDegree.trans (by simp [degree])))⟩
  | succ n ih =>
      have hq : q ≠ 0 := by
        intro h
        simp [h] at degree
      have hu : ¬ IsUnit q := by
        intro h
        simpa [natDegree_eq_of_degree_eq_some (degree_eq_zero_of_isUnit h)] using degree
      obtain ⟨f, ir, divides⟩ := WfDvdMonoid.exists_irreducible_factor hu hq
      let I : Ideal F[X] := Ideal.span {f}
      letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ir
      letI : Field (F[X] ⧸ I) := Ideal.Quotient.field I
      let mk := Ideal.Quotient.mk I
      let rho := mk.comp C
      let a := mk X
      have root_f : f.eval₂ rho a = 0 := by
        rw [← hom_eval₂, eval₂_C_X]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      have hr : IsRoot (q.map rho) a := by
        obtain ⟨g, rfl⟩ := divides
        rw [IsRoot.def, eval_map, eval₂_mul, root_f, zero_mul]
      obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hr
      have ng : g.natDegree = n := by
        have h := congrArg natDegree hg
        rw [natDegree_map, degree, natDegree_mul (X_sub_C_ne_zero a), natDegree_X_sub_C] at h
        · omega
        · intro hzero
          apply hq
          apply (Polynomial.map_injective _ rho.injective)
          simpa [hzero] using hg
      obtain ⟨E, FE, e, hs⟩ := ih g ng
      letI := FE
      refine ⟨E, FE, e.comp rho, ?_⟩
      rw [← Polynomial.map_map, hg, Polynomial.map_mul]
      exact ((Splits.X_sub_C a).map e).mul hs

abbrev PoleScalars (k : ℕ) : Type :=
  (exists_split_extension _ (rootPolynomial k) rfl).choose

instance (k : ℕ) : Field (PoleScalars k) :=
  (exists_split_extension _ (rootPolynomial k) rfl).choose_spec.choose

abbrev poleEmbedding (k : ℕ) : ℚ →+* PoleScalars k :=
  (exists_split_extension _ (rootPolynomial k) rfl).choose_spec.choose_spec.choose

instance (k : ℕ) : Algebra ℚ (PoleScalars k) := (poleEmbedding k).toAlgebra

instance (k : ℕ) : CharZero (PoleScalars k) :=
  ⟨fun a b h => Nat.cast_injective (R := ℚ) ((poleEmbedding k).injective (by
    simpa only [map_natCast] using h))⟩

theorem poleScalars_splits (k : ℕ) :
    ((rootPolynomial k).map (algebraMap ℚ (PoleScalars k))).Splits :=
  (exists_split_extension _ (rootPolynomial k) rfl).choose_spec.choose_spec.choose_spec

end
end DiameterSix.Slope
end
end
