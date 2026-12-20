import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDTrans
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDivDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeADual

/- GrDTransverse -/
section
/-!
# Transverse directions and contraction on the exterior algebra
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD
open Finset Dwork Gysin MvPolynomial
open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open scoped Classical

variable {n K N : ℕ}

-- The contraction computation adapts the exterior multiplication
-- identities in Goldbach Proofs, TgfqtLong.Exterior (Apache-2.0).
private theorem cut_swap (i j : Fin n) :
    cut 2 i * cut 2 j = -(cut 2 j * cut 2 i) := by
  apply LinearMap.ext
  intro x
  funext S
  by_cases h : i = j
  · subst j; simp [cut_def]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [cut_def,hi,hj,h,Ne.symm h]
  rw [← mul_assoc,mul_comm (sgn 2 S i),interchange 2 hi hj h,neg_mul,
    mul_comm (sgn 2 (insert j S) i),mul_assoc,insert_comm]

theorem dn_sq (w : Fin n → ℂ_[2]) : dn w * dn w = 0 := by
  have h := skew w w cut_swap
  apply LinearMap.ext
  intro x
  funext S
  exact neg_eq_self.mp (congrFun (DFunLike.congr_fun h.symm x) S)

namespace Family
variable (A : Family n K N)

theorem slope_chart (s : A.FaceT) (j : Fin K) (hj : j ∈ s.val) :
    A.slope j = (A.chart s).a ((A.chart s).pl j) := by
  funext i
  have hd := (A.chart s).dL ((A.chart s).pl j) i
  rw [← (A.chart s).place_eq j hj,(A.chart s).corr j hj,
    show eqn n A.β A.u j = A.L j by rfl,A.deriv_L] at hd
  exact C_injective (Var n) ℂ_[2] hd

theorem transverse_direction (s : A.FaceT) (j : Fin K) (hj : j ∈ s.val) :
    ∃ w : Fin n → ℂ_[2], (∀ i, ‖w i‖ ≤ 1) ∧
      (∀ i : Fin n, s.val.card ≤ i.val → w i = 0) ∧
      A.slope j ⬝ᵥ w = 1 ∧ ∀ l ∈ s.val, l ≠ j → A.slope l ⬝ᵥ w = 0 := by
  refine ⟨(A.chart s).b ((A.chart s).pl j),fun i =>
    (norm_le_pi_norm _ i).trans ((A.chart s).norm_b _),?_,?_,?_⟩
  · intro i hi
    have hne := ((A.pl_lt s hj).trans_le hi).ne.symm
    rw [A.tail_dual s (mt (A.axes_iff s i).mp (not_lt_of_ge hi)),
      ite_eq_right (mt (congrArg Fin.val) hne)]
  · rw [A.slope_chart s j hj,(A.chart s).dual _ (mem_univ _) _ (mem_univ _),
      ite_eq_left rfl]
  · intro l hl hlj
    have hne : (A.chart s).pl l ≠ (A.chart s).pl j := by
      intro h
      apply hlj
      apply (A.chart s).mono.injOn hl hj
      rw [(A.chart s).place_eq l hl,(A.chart s).place_eq j hj,h]
    rw [A.slope_chart s l hl,(A.chart s).dual _ (mem_univ _) _ (mem_univ _),
      ite_eq_right hne]

end Family

end ChowlaAndTwinPrimeOverFqT.Pole.RelD
end
end
