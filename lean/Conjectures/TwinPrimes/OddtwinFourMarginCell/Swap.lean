import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge02

namespace OddtwinFourMarginCellProof

open scoped Classical Polynomial
open Polynomial Finset
open Conjectures.Goldbach.DswProp26Bridge

noncomputable section

variable {K : Type} [Field K] [Fintype K] {n y : ℕ} {s : K}

lemma dsw_swap_ne (hs : s ≠ 0) {h : K[X]} (hh_ne : h ≠ 0) :
    -C s⁻¹ * h ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero hs))) hh_ne

lemma dsw_swap_mem (hs : s ≠ 0) {h : K[X]}
    (hh : h - C (1 - s) * X ^ n ∈ dswV K n) :
    -C s⁻¹ * h - C (1 - s⁻¹) * X ^ n ∈ dswV K n := by
  apply mem_dswV_iff.mpr
  have hm := (OddTwin.V K n).smul_mem (-s⁻¹) (mem_dswV_iff.mp hh)
  rw [Polynomial.smul_eq_C_mul, map_neg, mul_sub, ← mul_assoc, ← map_neg,
    ← map_mul, show -s⁻¹ * (1 - s) = 1 - s⁻¹ by
      rw [neg_mul, mul_sub, mul_one, inv_mul_cancel₀ hs, neg_sub]] at hm
  rw [map_neg] at hm
  exact hm

lemma dsw_swap_density (hs : s ≠ 0) (h : K[X]) :
    dswDensity K y (-C s⁻¹ * h) = dswDensity K y h := by
  have hu : IsUnit (-C s⁻¹ : K[X]) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hs))).neg
  unfold dswDensity
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [hu.dvd_mul_left]

lemma dsw_swap (hs : s ≠ 0) {h : K[X]}
    (hh : h - C (1 - s) * X ^ n ∈ dswV K n) (f g : K[X] → ℝ) :
    (∑ F ∈ dswM K n,
      let G := C s * F + h
      if dswRough K y (F * G) then f F * g G else 0) =
    ∑ F ∈ dswM K n,
      let G := C s⁻¹ * F + (-C s⁻¹ * h)
      if dswRough K y (F * G) then g F * f G else 0 := by
  refine Finset.sum_bij (fun F _ => C s * F + h)
    (fun F hF => mem_dswM_iff.mpr (affine_mem_M hh (mem_dswM_iff.mp hF)))
    (fun F _ F' _ he => ?_) (fun G hG => ?_) (fun F _ => ?_)
  · exact mul_left_cancel₀ (C_ne_zero.mpr hs) (add_right_cancel he)
  · refine ⟨C s⁻¹ * (G - h),
      mem_dswM_iff.mpr (inv_affine_mem_M hs hh (mem_dswM_iff.mp hG)), ?_⟩
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul, sub_add_cancel]
  · have hinv : C s⁻¹ * (C s * F + h) + -C s⁻¹ * h = F := by
      rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul,
        neg_mul, add_neg_cancel_right]
    dsimp only
    rw [hinv, mul_comm F (C s * F + h), mul_comm (f F)]

end

end OddtwinFourMarginCellProof
