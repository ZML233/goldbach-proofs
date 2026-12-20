import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace EHP
def singularAngularKernel (x t : ℝ) : ℝ := |Real.sin t| ^ (-x)
theorem singularAngularKernel_nonneg (x t : ℝ) : 0 ≤ singularAngularKernel x t :=
  Real.rpow_nonneg (abs_nonneg _) _
theorem singularAngularKernel_measurable (x : ℝ) : Measurable (singularAngularKernel x) := by
  unfold singularAngularKernel
  fun_prop
theorem singularAngularKernel_half_bound (x t : ℝ) (hx : 0 ≤ x)
    (ht : 0 < t) (htπ : t ≤ Real.pi / 2) :
    singularAngularKernel x t ≤ (Real.pi / 2) ^ x * t ^ (-x) := by
  have hs := Real.mul_le_sin ht.le htπ
  have hpos : 0 < 2 / Real.pi * t := by positivity
  have H := Real.rpow_le_rpow_of_nonpos hpos (hs.trans (le_abs_self _)) (by linarith : -x ≤ 0)
  calc
    singularAngularKernel x t ≤ (2 / Real.pi * t) ^ (-x) := H
    _ = _ := by
      rw [Real.mul_rpow (by positivity) ht.le]
      congr 1
      rw [show 2 / Real.pi = (Real.pi / 2)⁻¹ by field_simp]
      rw [Real.inv_rpow Real.pi_div_two_pos.le, Real.rpow_neg Real.pi_div_two_pos.le,
        inv_inv]
theorem singularAngularKernel_half_integrable (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    IntervalIntegrable (singularAngularKernel x) volume 0 (Real.pi / 2) := by
  have hi : IntervalIntegrable (fun t : ℝ => (Real.pi / 2) ^ x * t ^ (-x))
      volume 0 (Real.pi / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -x)).const_mul _
  apply hi.mono_fun' (singularAngularKernel_measurable x).aestronglyMeasurable
  rw [uIoc_of_le Real.pi_div_two_pos.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (singularAngularKernel_nonneg x t)]
  exact singularAngularKernel_half_bound x t hx ht.1 ht.2
theorem singularAngularKernel_half_integral_le (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), singularAngularKernel x t) ≤
      Real.pi / (2 * (1 - x)) := by
  have hi : IntervalIntegrable (fun t : ℝ => (Real.pi / 2) ^ x * t ^ (-x))
      volume 0 (Real.pi / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -x)).const_mul _
  calc
    _ ≤ ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2) ^ x * t ^ (-x) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_div_two_pos.le
        (singularAngularKernel_half_integrable x hx hx1) hi
      intro t ht
      exact singularAngularKernel_half_bound x t hx ht.1 ht.2.le
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith : -x + 1 ≠ 0), sub_zero,
        ← mul_div_assoc, ← Real.rpow_add Real.pi_div_two_pos]
      rw [show x + (-x + 1) = 1 by ring, Real.rpow_one,
        show -x + 1 = 1 - x by ring, div_div]
theorem singularAngularKernel_reflect (x t : ℝ) :
    singularAngularKernel x (Real.pi - t) = singularAngularKernel x t := by
  simp [singularAngularKernel, Real.sin_pi_sub]
theorem singularAngularKernel_periodic (x : ℝ) :
    Function.Periodic (singularAngularKernel x) Real.pi := by
  intro t
  simp [singularAngularKernel, Real.sin_add_pi]
set_option maxHeartbeats 8000000 in
theorem singularAngularKernel_integrable (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    IntervalIntegrable (singularAngularKernel x) volume 0 (2 * Real.pi) := by
  have hhalf := singularAngularKernel_half_integrable x hx hx1
  have hsecond : IntervalIntegrable (singularAngularKernel x) volume (Real.pi / 2) Real.pi := by
    have h := (hhalf.comp_sub_left Real.pi).symm
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    simpa only [singularAngularKernel_reflect] using h
  have hpi := hhalf.trans hsecond
  have hlast : IntervalIntegrable (singularAngularKernel x) volume Real.pi (2 * Real.pi) := by
    have h := hpi.comp_sub_right Real.pi
    have e : (fun t ↦ singularAngularKernel x (t - Real.pi)) = singularAngularKernel x := by
      funext t
      simpa only [sub_add_cancel] using ((singularAngularKernel_periodic x) (t - Real.pi)).symm
    rw [zero_add, ← two_mul, e] at h
    exact h
  exact hpi.trans hlast
theorem singularAngularKernel_integral_le (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), singularAngularKernel x t) ≤
      2 * Real.pi / (1 - x) := by
  have hi := singularAngularKernel_integrable x hx hx1
  have hpi : IntervalIntegrable (singularAngularKernel x) volume 0 Real.pi :=
    hi.mono_set (by
      rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact Icc_subset_Icc le_rfl (by linarith [Real.pi_pos]))
  have hhalf := singularAngularKernel_half_integrable x hx hx1
  have hsecond : IntervalIntegrable (singularAngularKernel x) volume (Real.pi / 2) Real.pi :=
    hi.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi),
        uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact Icc_subset_Icc Real.pi_div_two_pos.le (by linarith [Real.pi_pos]))
  have hlast : IntervalIntegrable (singularAngularKernel x) volume Real.pi (2 * Real.pi) :=
    hi.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi),
        uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact Icc_subset_Icc Real.pi_pos.le le_rfl)
  have href : (∫ t in (Real.pi / 2)..Real.pi, singularAngularKernel x t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), singularAngularKernel x t := by
    calc
      _ = ∫ t in (Real.pi / 2)..Real.pi, singularAngularKernel x (Real.pi - t) := by
        simp only [singularAngularKernel_reflect]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; congr 1 <;> ring
  have hshift : (∫ t in Real.pi..(2 * Real.pi), singularAngularKernel x t) =
      ∫ t in (0 : ℝ)..Real.pi, singularAngularKernel x t := by
    calc
      _ = ∫ t in Real.pi..(2 * Real.pi), singularAngularKernel x (t - Real.pi) := by
        apply intervalIntegral.integral_congr
        intro t _
        simpa using (singularAngularKernel_periodic x) (t - Real.pi)
      _ = _ := by rw [intervalIntegral.integral_comp_sub_right]; congr 1 <;> ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hpi hlast, hshift,
    ← intervalIntegral.integral_add_adjacent_intervals hhalf hsecond, href]
  have H := singularAngularKernel_half_integral_le x hx hx1
  have he : 4 * (Real.pi / (2 * (1 - x))) = 2 * Real.pi / (1 - x) := by
    field_simp
    ring
  linarith
theorem singularAngularKernel_lintegral_le (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    (∫⁻ t in Ioc 0 (2 * Real.pi), ENNReal.ofReal (singularAngularKernel x t)) ≤
      ENNReal.ofReal (2 * Real.pi / (1 - x)) := by
  have hi := (singularAngularKernel_integrable x hx hx1).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun t => singularAngularKernel_nonneg x t))]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact singularAngularKernel_integral_le x hx hx1
theorem ae_sin_ne_zero : ∀ᵐ t : ℝ, Real.sin t ≠ 0 := by
  have hc : {t : ℝ | Real.sin t = 0}.Countable := by
    apply (countable_range (fun k : ℤ => (k : ℝ) * Real.pi)).mono
    intro t ht
    exact Real.sin_eq_zero_iff.mp ht
  exact hc.ae_notMem volume
end EHP
