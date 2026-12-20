import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0244
import Conjectures.Erdos.P114.M0221
import Conjectures.Erdos.P114.M0658
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace EHP
theorem one_sub_negative_rpow_le (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    0 ≤ 1 - (1 + y) ^ (-a) ∧ 1 - (1 + y) ^ (-a) ≤ a * y := by
  have hpos : 0 < 1 + y := by linarith
  refine ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)), ?_⟩
  have hl := Real.log_le_sub_one_of_pos hpos
  have he := Real.add_one_le_exp (-a * Real.log (1 + y))
  rw [Real.rpow_def_of_pos hpos]
  rw [mul_comm (Real.log (1 + y)) (-a)]
  nlinarith
def powerCurveCorrection (x τ t : ℝ) : ℝ :=
  t ^ (x - 1) * (1 - (1 + τ ^ 2 * t ^ 2) ^ (-(1 + x) / 2))
theorem powerCurveCorrection_bounds (x τ t : ℝ) (hx : 0 < x) (ht : 0 ≤ t) :
    0 ≤ powerCurveCorrection x τ t ∧
      powerCurveCorrection x τ t ≤ (1 + x) / 2 * τ ^ 2 * t ^ (x + 1) := by
  have H := one_sub_negative_rpow_le ((1 + x) / 2) (τ ^ 2 * t ^ 2)
    (by positivity) (by positivity)
  rw [show -((1 + x) / 2) = -(1 + x) / 2 by ring] at H
  refine ⟨mul_nonneg (Real.rpow_nonneg ht _) H.1, ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp [powerCurveCorrection, Real.zero_rpow (by linarith : x + 1 ≠ 0)]
  calc
    powerCurveCorrection x τ t ≤ t ^ (x - 1) * (((1 + x) / 2) * (τ ^ 2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left H.2 (Real.rpow_nonneg ht.le _)
    _ = _ := by
      have hp : t ^ (x - 1) * t ^ (2 : ℕ) = t ^ (x + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht]
        congr 1
        norm_num
        ring
      calc
        _ = ((1 + x) / 2 * τ ^ 2) * (t ^ (x - 1) * t ^ (2 : ℕ)) := by ring
        _ = _ := by rw [hp]
theorem powerCurveCorrection_integrable (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    IntervalIntegrable (powerCurveCorrection x τ) volume 0 T := by
  have hi : IntervalIntegrable (fun t : ℝ => (1 + x) / 2 * τ ^ 2 * t ^ (x + 1)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < x + 1)).const_mul _
  have hm : Measurable (powerCurveCorrection x τ) := by unfold powerCurveCorrection; fun_prop
  apply hi.mono_fun' hm.aestronglyMeasurable
  rw [uIoc_of_le hT]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨h0, h1⟩ := powerCurveCorrection_bounds x τ t hx ht.1.le
  simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1
theorem power_curve_correction_integral_bound (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    2 * (∫ t in (0 : ℝ)..T, powerCurveCorrection x τ t) ≤
      (1 + x) * τ ^ 2 * T ^ (2 + x) / (2 + x) := by
  have hi : IntervalIntegrable (fun t : ℝ => (1 + x) / 2 * τ ^ 2 * t ^ (x + 1)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < x + 1)).const_mul _
  have H := intervalIntegral.integral_mono_on hT (powerCurveCorrection_integrable x τ T hx hT) hi
    (fun t ht => (powerCurveCorrection_bounds x τ t hx ht.1).2)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : x + 1 + 1 ≠ 0), sub_zero,
    show x + 1 + 1 = 2 + x by ring] at H
  calc
    _ ≤ 2 * (((1 + x) / 2 * τ ^ 2) * (T ^ (2 + x) / (2 + x))) := by linarith
    _ = _ := by ring
end EHP
end
end
section
noncomputable section
open Complex Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def powerMovedDensity (x τ t : ℝ) : ℝ :=
  |t| ^ (x - 1) * (1 + τ ^ 2 * t ^ 2) ^ (-(1 + x) / 2)
theorem powerMovedDensity_nonneg (x τ t : ℝ) : 0 ≤ powerMovedDensity x τ t := by
  unfold powerMovedDensity
  positivity
theorem powerMovedDensity_even (x τ : ℝ) : Function.Even (powerMovedDensity x τ) := by
  intro t
  simp only [powerMovedDensity, abs_neg, neg_sq]
theorem imaginary_mobius_power_density (x τ t : ℝ) :
    (1 / ‖1 - (τ : ℂ) * I * (t : ℂ)‖ ^ 2) *
        ‖mobius ((τ : ℂ) * I) (t : ℂ)‖ ^ (x - 1) = powerMovedDensity x τ t := by
  let d : ℝ := ‖1 - (τ : ℂ) * I * (t : ℂ)‖
  have hd : 0 < d := norm_pos_iff.mpr (imaginary_mobius_real_no_pole τ t)
  have hdpow : d ^ 2 = 1 + τ ^ 2 * t ^ 2 := norm_imaginary_mobius_denominator_sq τ t
  have hp : (1 + τ ^ 2 * t ^ 2) ^ (-(1 + x) / 2) = d ^ (-(1 + x)) := by
    rw [← hdpow, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    congr 1
    norm_num
    ring
  change (1 / d ^ 2) * ‖mobius ((τ : ℂ) * I) (t : ℂ)‖ ^ (x - 1) = _
  rw [mobius, norm_div, Complex.norm_real, Real.norm_eq_abs]
  change (1 / d ^ 2) * (|t| / d) ^ (x - 1) = _
  rw [Real.div_rpow (abs_nonneg t) hd.le, powerMovedDensity, hp]
  rw [one_div, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hd.le,
    ← Real.rpow_neg hd.le]
  calc
    _ = |t| ^ (x - 1) * (d ^ (-(2 : ℝ)) * d ^ (-(x - 1))) := by ring
    _ = _ := by rw [← Real.rpow_add hd]; congr 2; ring
theorem power_moved_interval_length (n : ℕ) (hn : 2 ≤ n) (τ a b : ℝ) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc a b))) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (powerMovedDensity ((n : ℝ)⁻¹) τ t) := by
  have hnp : 0 < (X ^ n : ℂ[X]).natDegree := by simp; omega
  have H := inverse_mobius_real_interval_length (X ^ n : ℂ[X]) hnp ((τ : ℂ) * I) a b
    (fun t _ => imaginary_mobius_real_no_pole τ t)
  simp only [eval_pow, eval_X] at H
  rw [H]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht0
  have hm0 : mobius ((τ : ℂ) * I) (t : ℂ) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr ht0) (imaginary_mobius_real_no_pole τ t)
  rw [inverseSpeed_X_pow n hn _ hm0, ← ENNReal.ofReal_mul (by positivity),
    imaginary_mobius_power_density]
end EHP
end
end
section
noncomputable section
open Complex Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem powerMovedDensity_le (x τ t : ℝ) (hx : 0 < x) :
    powerMovedDensity x τ t ≤ |t| ^ (x - 1) := by
  have hD : 1 ≤ 1 + τ ^ 2 * t ^ 2 := by nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg t)]
  have H := Real.rpow_le_one_of_one_le_of_nonpos hD
    (show -(1 + x) / 2 ≤ 0 by linarith)
  simpa only [mul_one, powerMovedDensity] using mul_le_mul_of_nonneg_left H
    (Real.rpow_nonneg (abs_nonneg t) (x - 1))
theorem powerMovedDensity_integrable_nonneg (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    IntervalIntegrable (powerMovedDensity x τ) volume 0 T := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (x - 1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hm : Measurable (powerMovedDensity x τ) := by unfold powerMovedDensity; fun_prop
  apply hi.mono_fun' hm.aestronglyMeasurable
  rw [uIoc_of_le hT]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (powerMovedDensity_nonneg x τ t),
    abs_of_nonneg ht.1.le] using powerMovedDensity_le x τ t hx
theorem powerMovedDensity_integrable_symmetric (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    IntervalIntegrable (powerMovedDensity x τ) volume (-T) T := by
  have hi := powerMovedDensity_integrable_nonneg x τ T hx hT
  have he : (fun t => powerMovedDensity x τ (-t)) = powerMovedDensity x τ :=
    funext (powerMovedDensity_even x τ)
  have hj : IntervalIntegrable (powerMovedDensity x τ) volume (-T) 0 := by
    simpa only [neg_zero, he] using
      ((IntervalIntegrable.iff_comp_neg (a := 0) (b := T)
        (f := powerMovedDensity x τ)).mp hi).symm
  exact hj.trans hi
theorem powerMovedDensity_integral_symmetric (x τ T : ℝ) (hx : 0 < x) (hT : 0 ≤ T) :
    (∫ t in -T..T, powerMovedDensity x τ t) =
      2 * ∫ t in (0 : ℝ)..T, powerMovedDensity x τ t := by
  have hi := powerMovedDensity_integrable_nonneg x τ T hx hT
  have he : (fun t => powerMovedDensity x τ (-t)) = powerMovedDensity x τ :=
    funext (powerMovedDensity_even x τ)
  have hj : IntervalIntegrable (powerMovedDensity x τ) volume (-T) 0 := by
    simpa only [neg_zero, he] using
      ((IntervalIntegrable.iff_comp_neg (a := 0) (b := T)
        (f := powerMovedDensity x τ)).mp hi).symm
  have heq : (∫ t in -T..0, powerMovedDensity x τ t) =
      ∫ t in (0 : ℝ)..T, powerMovedDensity x τ t := by
    simpa only [neg_zero, he] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := T) (powerMovedDensity x τ)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hj hi, heq]
  ring
theorem power_moved_symmetric_length (n : ℕ) (hn : 2 ≤ n) (τ T : ℝ) (hT : 0 ≤ T) :
    (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
      (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal =
      2 * ∫ t in (0 : ℝ)..T, powerMovedDensity ((n : ℝ)⁻¹) τ t := by
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hi := powerMovedDensity_integrable_symmetric ((n : ℝ)⁻¹) τ T hx hT
  have hle : -T ≤ T := by linarith
  have hI : IntegrableOn (powerMovedDensity ((n : ℝ)⁻¹) τ) (Icc (-T) T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hi
  rw [power_moved_interval_length n hn, ← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun t => powerMovedDensity_nonneg _ τ t)),
    ENNReal.toReal_ofReal (integral_nonneg (fun t => powerMovedDensity_nonneg _ τ t)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  exact powerMovedDensity_integral_symmetric _ τ T hx hT
theorem power_moved_symmetric_length_loss (n : ℕ) (hn : 2 ≤ n) (τ T : ℝ) (hT : 0 ≤ T) :
    (μH[1] ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal =
          2 * ∫ t in (0 : ℝ)..T, powerCurveCorrection ((n : ℝ)⁻¹) τ t := by
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hzero := power_moved_symmetric_length n hn 0 T hT
  have hm0 : mobius (0 : ℂ) = id := by funext w; simp [mobius]
  simp only [Complex.ofReal_zero, zero_mul, hm0, image_id] at hzero
  rw [hzero, power_moved_symmetric_length n hn τ T hT, ← mul_sub,
    ← intervalIntegral.integral_sub (powerMovedDensity_integrable_nonneg _ 0 T hx hT)
      (powerMovedDensity_integrable_nonneg _ τ T hx hT)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  simp only [powerMovedDensity, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero,
    Real.one_rpow, mul_one, powerCurveCorrection, abs_of_nonneg ht.1]
  ring
theorem power_moved_symmetric_length_loss_bound (n : ℕ) (hn : 2 ≤ n) (τ T : ℝ) (hT : 0 ≤ T) :
    (μH[1] ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal ≤
          (1 + (n : ℝ)⁻¹) * τ ^ 2 * T ^ (2 + (n : ℝ)⁻¹) / (2 + (n : ℝ)⁻¹) := by
  rw [power_moved_symmetric_length_loss n hn τ T hT]
  exact power_curve_correction_integral_bound _ τ T
    (inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))) hT
end EHP
end
end
section
noncomputable section
open Complex Polynomial Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem bounded_interval_relative_length_comparison (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (T τ : ℝ) (hT : 1 < T) (hτ : 0 ≤ τ) (hsmall : τ * T < 1) :
    ((μH[1] ((F ((τ : ℂ) * I)).eval ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal) -
    ((μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal) ≤
      seriesPerturbationFactor (τ * T) *
        (mobiusUniversalBound n * (T / 2) ^ ((n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) +
      (1 + (n : ℝ)⁻¹) * τ ^ 2 * T ^ (2 + (n : ℝ)⁻¹) / (2 + (n : ℝ)⁻¹) := by
  have hnorm : ‖(τ : ℂ) * I‖ = τ := by simp [abs_of_nonneg hτ]
  have hbound := bounded_real_target_growth_limit n hn F hF hder hcv T hT
    ((τ : ℂ) * I) (by simpa only [hnorm] using hsmall)
  rw [hnorm] at hbound
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hd0 : 0 < (F 0).natDegree := by rw [(hF 0 h0).2.1]; omega
  have hfinite := (inverse_line_segment_length_lt_top (F 0) hd0 (-T) T).ne
  have hx : (n : ℝ)⁻¹ < 1 := by
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact (inv_lt_one₀ (by linarith)).mpr hnR
  have herror : 0 ≤ seriesPerturbationFactor (τ * T) *
      (mobiusUniversalBound n * (T / 2) ^ ((n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) :=
    mul_nonneg (seriesPerturbationFactor_nonneg _ (mul_nonneg hτ (by linarith)))
      (div_nonneg (mul_nonneg (mobiusUniversalBound_nonneg n hn)
        (Real.rpow_nonneg (by linarith) _)) (by linarith))
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite, ENNReal.ofReal_ne_top⟩) hbound
  rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herror] at H
  have Hmodel := power_moved_symmetric_length_loss_bound n hn τ T (by linarith)
  linarith
end EHP
end
end
