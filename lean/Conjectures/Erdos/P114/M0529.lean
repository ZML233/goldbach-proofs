import Conjectures.Erdos.P114.M0510
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem weightedRootDefect_translate {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (b z : ℂ) :
    weightedRootDefect (fun j => ξ j + b) w (z + b) =
      weightedRootDefect ξ w z := by
  simp [weightedRootDefect]
theorem weightedRootDefect_mul {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (a z : ℂ) :
    weightedRootDefect (fun j => a * ξ j) w (a * z) =
      ‖a‖⁻¹ * weightedRootDefect ξ w z := by
  have he (j : Fin m) : 1 / (a * z - a * ξ j) =
      a⁻¹ * (1 / (z - ξ j)) := by
    rw [← mul_sub]
    simp [div_eq_mul_inv, mul_comm]
  have hs : (∑ j, w j • (a⁻¹ * (1 / (z - ξ j)))) =
      a⁻¹ * ∑ j, w j • (1 / (z - ξ j)) := by
    simp only [← mul_smul_comm, Finset.mul_sum]
  unfold weightedRootDefect
  simp_rw [he]
  rw [hs, norm_mul]
  simp only [norm_mul, norm_inv]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem weightedRootEnergy_translate {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (b : ℂ) :
    weightedRootEnergy (fun j => ξ j + b) w = weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  apply congrArg (fun t : ℝ≥0∞ => (ENNReal.ofReal Real.pi)⁻¹ * t)
  have hM : Measurable (fun z : ℂ =>
      ENNReal.ofReal (weightedRootDefect (fun j => ξ j + b) w z)) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ w)
  have hh := (measurePreserving_add_right (volume : Measure ℂ) b).lintegral_comp hM
  simpa only [weightedRootDefect_translate] using hh.symm
theorem weightedRootEnergy_rotate {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (a : ℂ) (ha : ‖a‖ = 1) :
    weightedRootEnergy (fun j => a * ξ j) w = weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  apply congrArg (fun t : ℝ≥0∞ => (ENNReal.ofReal Real.pi)⁻¹ * t)
  have hM : Measurable (fun z : ℂ =>
      ENNReal.ofReal (weightedRootDefect (fun j => a * ξ j) w z)) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ w)
  have hrep : Complex.exp ((a.arg : ℂ) * Complex.I) = a := by
    simpa only [ha, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I a
  have hh := (rotation (Circle.exp a.arg)).measurePreserving.lintegral_comp hM
  simpa only [rotation_apply, Circle.coe_exp, hrep, weightedRootDefect_mul, ha, inv_one, one_mul]
    using hh.symm
theorem lintegral_complex_positive_scale (f : ℂ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal ((r ^ 2)⁻¹) * ∫⁻ z : ℂ, f z := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
  have H := e.toMeasurableEquiv.measurableEmbedding.lintegral_map
      (μ := (volume : Measure ℂ)) f
  change (∫⁻ z, f z ∂Measure.map (fun z : ℂ => r • z) volume) =
    ∫⁻ z : ℂ, f (r • z) at H
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure] at H
  simpa only [Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr)),
    smul_eq_mul, Complex.real_smul] using H.symm
theorem weightedRootEnergy_positive_scale {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (r : ℝ) (hr : 0 < r) :
    weightedRootEnergy (fun j => (r : ℂ) * ξ j) w =
      ENNReal.ofReal r * weightedRootEnergy ξ w := by
  let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal
    (weightedRootDefect (fun j => (r : ℂ) * ξ j) w z)
  have hs : (∫⁻ z : ℂ, f ((r : ℂ) * z)) =
      ENNReal.ofReal r⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z) := by
    simp only [f, weightedRootDefect_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [lintegral_complex_positive_scale f r hr] at hs
  have hc : ENNReal.ofReal (r^2) * ENNReal.ofReal ((r^2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r), mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')]
    norm_num
  have hc' : ENNReal.ofReal (r^2) * ENNReal.ofReal r⁻¹ = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    field_simp
  have hres := congrArg (fun t : ℝ≥0∞ => ENNReal.ofReal (r^2) * t) hs
  simp only [← mul_assoc, hc, hc', one_mul] at hres
  unfold weightedRootEnergy
  change (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, f z) = _
  rw [hres]
  ring
theorem weightedRootEnergy_affine {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (a b : ℂ) (ha : a ≠ 0) :
    weightedRootEnergy (fun j => a * ξ j + b) w =
      ENNReal.ofReal ‖a‖ * weightedRootEnergy ξ w := by
  rw [weightedRootEnergy_translate]
  let u := a / (‖a‖ : ℂ)
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, div_self hr.ne']
  have he : (fun j => a * ξ j) = (fun j => (‖a‖ : ℂ) * (u * ξ j)) := by
    funext j
    dsimp [u]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [he, weightedRootEnergy_positive_scale _ w ‖a‖ hr, weightedRootEnergy_rotate ξ w u hu]
end EHP
