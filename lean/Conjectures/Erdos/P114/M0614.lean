import Conjectures.Erdos.P114.M0063
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Slope
import Conjectures.Erdos.P114.M0607
import Conjectures.Erdos.P114.M0606
section
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def eulerCorrectionKernel (a y : ℝ) : ℝ :=
  y ^ (-2 * a) * ((1 - y) ^ (a - 1) - 1)
theorem eulerCorrectionKernel_bounds (a y : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 ≤ eulerCorrectionKernel a y ∧
      eulerCorrectionKernel a y ≤ y ^ (1 - 2 * a) * (1 - y) ^ (a - 1) := by
  have ht : 0 < 1 - y := sub_pos.mpr hy.2
  have ht1 : 1 - y ≤ 1 := by linarith [hy.1]
  have hp := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith : a - 1 ≤ 0)
  have hp' : (1 - y) ^ (a - 1) * (1 - y) ≤ 1 := by
    rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    exact Real.rpow_le_one ht.le ht1 ha.le
  have he : y ^ (-2 * a) * y = y ^ (1 - 2 * a) := by
    rw [← Real.rpow_add_one hy.1.ne']
    congr 1
    ring
  refine ⟨mul_nonneg (Real.rpow_nonneg hy.1.le _) (sub_nonneg.mpr hp), ?_⟩
  calc
    eulerCorrectionKernel a y ≤ y ^ (-2 * a) * (y * (1 - y) ^ (a - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy.1.le _)
      nlinarith [hp']
    _ = _ := by rw [← mul_assoc, he]
theorem eulerCorrectionKernel_integrable (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    IntervalIntegrable (eulerCorrectionKernel a) volume 0 1 := by
  have hb := realBetaIntegral_convergent (2 - 2 * a) a (by linarith) ha
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb ⊢
  rw [show 2 - 2 * a - 1 = 1 - 2 * a by ring] at hb
  have hm : Measurable (eulerCorrectionKernel a) := by unfold eulerCorrectionKernel; fun_prop
  apply hb.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have H := eulerCorrectionKernel_bounds a y ha ha1 hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg H.1] using H.2
def eulerCorrectionPrimitive (a y : ℝ) : ℝ :=
  y ^ (1 - 2 * a) * ((1 - y) ^ a - 1)
theorem eulerCorrectionPrimitive_bound (a y : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖eulerCorrectionPrimitive a y‖ ≤ y ^ (2 - 2 * a) := by
  by_cases hy0 : y = 0
  · simp [hy0, eulerCorrectionPrimitive, Real.zero_rpow (by linarith : 2 - 2 * a ≠ 0)]
  have hy' : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  have ht : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have ht1 : 1 - y ≤ 1 := by linarith [hy.1]
  have hp := Real.rpow_le_one ht ht1 ha.le
  have hpl : 1 - y ≤ (1 - y) ^ a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht ht1 ha.le ha1.le
  rw [eulerCorrectionPrimitive, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1 _),
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hp)]
  calc
    y ^ (1 - 2 * a) * -((1 - y) ^ a - 1) ≤ y ^ (1 - 2 * a) * y :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hy.1 _)
    _ = _ := by
      rw [← Real.rpow_add_one hy'.ne']
      congr 1
      ring
theorem eulerCorrectionPrimitive_continuousOn (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ContinuousOn (eulerCorrectionPrimitive a) (Icc (0 : ℝ) 1) := by
  intro y hy
  by_cases hy0 : y = 0
  · subst y
    have hF0 : eulerCorrectionPrimitive a 0 = 0 := by simp [eulerCorrectionPrimitive]
    rw [ContinuousWithinAt, hF0, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact eulerCorrectionPrimitive_bound a y ha ha1 hy
    · have hc : ContinuousAt (fun y : ℝ => y ^ (2 - 2 * a)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by linarith : 0 ≤ 2 - 2 * a))
      have H := hc.tendsto
      simpa only [Real.zero_rpow (by linarith : 2 - 2 * a ≠ 0)] using
        H.mono_left (show 𝓝[Icc (0 : ℝ) 1] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · have h₁ : ContinuousAt (fun y : ℝ => y ^ (1 - 2 * a)) y :=
      continuousAt_id.rpow_const (Or.inl hy0)
    have h₂ : ContinuousAt (fun y : ℝ => (1 - y) ^ a) y :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr ha.le)
    exact (h₁.mul (h₂.sub continuousAt_const)).continuousWithinAt
theorem eulerCorrectionPrimitive_hasDerivAt (a y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (eulerCorrectionPrimitive a)
      ((1 - 2 * a) * eulerCorrectionKernel a y -
        (1 - a) * (y ^ (1 - 2 * a) * (1 - y) ^ (a - 1))) y := by
  have h₁ := (hasDerivAt_id y).rpow_const (p := 1 - 2 * a) (Or.inl hy.1.ne')
  have h₂ := ((hasDerivAt_id y).const_sub 1).rpow_const (p := a) (Or.inl (sub_pos.mpr hy.2).ne')
  change HasDerivAt (fun y : ℝ => y ^ (1 - 2 * a) * ((1 - y) ^ a - 1)) _ y
  convert! h₁.mul (h₂.sub_const 1) using 1
  simp only [id_eq, eulerCorrectionKernel, one_mul]
  have he₁ : y ^ (1 - 2 * a) = y ^ (-2 * a) * y := by
    rw [← Real.rpow_add_one hy.1.ne']
    congr 1
    ring
  have he₂ : (1 - y) ^ a = (1 - y) ^ (a - 1) * (1 - y) := by
    rw [← Real.rpow_add_one (sub_pos.mpr hy.2).ne', sub_add_cancel]
  rw [show 1 - 2 * a - 1 = -2 * a by ring, he₁, he₂]
  ring
theorem eulerCorrectionKernel_integral (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    (∫ y in (0 : ℝ)..1, eulerCorrectionKernel a y) - 1 / (2 * a - 1) =
      -(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a := by
  have ha0 : 0 < a := by linarith
  have hg := eulerCorrectionKernel_integrable a ha0 ha1
  have hb := realBetaIntegral_convergent (2 - 2 * a) a (by linarith) ha0
  rw [show 2 - 2 * a - 1 = 1 - 2 * a by ring] at hb
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (eulerCorrectionPrimitive_continuousOn a ha0 ha1)
    (fun y hy => eulerCorrectionPrimitive_hasDerivAt a y hy)
    ((hg.const_mul (1 - 2 * a)).sub (hb.const_mul (1 - a)))
  rw [intervalIntegral.integral_sub (hg.const_mul _) (hb.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at H
  have hF0 : eulerCorrectionPrimitive a 0 = 0 := by simp [eulerCorrectionPrimitive]
  have hF1 : eulerCorrectionPrimitive a 1 = -1 := by
    simp [eulerCorrectionPrimitive, Real.zero_rpow ha0.ne']
  rw [hF0, hF1, sub_zero] at H
  have hbdef : (∫ y in (0 : ℝ)..1, y ^ (1 - 2 * a) * (1 - y) ^ (a - 1)) =
      realBetaIntegral (2 - 2 * a) a := by
    simp only [realBetaIntegral, show 2 - 2 * a - 1 = 1 - 2 * a by ring]
  rw [hbdef] at H
  have hne : 2 * a - 1 ≠ 0 := by linarith
  apply (mul_right_cancel₀ hne)
  field_simp
  rw [show 2 * (1 - a) = 2 - 2 * a by ring]
  nlinarith [H]
end EHP
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def regularizedEulerKernel (a s y : ℝ) : ℝ :=
  y ^ (-a) * (s + y) ^ (-a)
theorem regularizedEulerKernel_bounds (a s y : ℝ) (ha : 0 < a)
    (hs : 0 ≤ s) (hy : 0 < y) :
    0 ≤ regularizedEulerKernel a s y ∧
      regularizedEulerKernel a s y ≤ y ^ (-2 * a) := by
  have hsy : 0 < s + y := add_pos_of_nonneg_of_pos hs hy
  refine ⟨mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hsy.le _), ?_⟩
  calc
    regularizedEulerKernel a s y ≤ y ^ (-a) * y ^ (-a) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy.le _)
      exact Real.rpow_le_rpow_of_nonpos hy (le_add_of_nonneg_left hs) (neg_nonpos.mpr ha.le)
    _ = _ := by rw [← Real.rpow_add hy]; congr 1; ring
theorem regularizedEulerKernel_tendsto (a y : ℝ) (hy : 0 < y) :
    Tendsto (fun s => regularizedEulerKernel a s y) (𝓝[>] (0 : ℝ))
      (𝓝 (y ^ (-2 * a))) := by
  have hc : ContinuousAt (fun s : ℝ => (s + y) ^ (-a)) 0 :=
    (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by simpa using hy.ne'))
  have H := (hc.const_mul (y ^ (-a))).tendsto.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simpa only [regularizedEulerKernel, zero_add, ← Real.rpow_add hy,
    show -a + -a = -2 * a by ring] using H
theorem regularizedEulerKernel_correction_tendsto (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun s : ℝ => ∫ y in Ioo (0 : ℝ) 1,
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1))
      (𝓝[>] 0) (𝓝 (∫ y in Ioo (0 : ℝ) 1, eulerCorrectionKernel a y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (eulerCorrectionKernel a)
  · apply Eventually.of_forall
    intro s
    have hm : Measurable (fun y : ℝ =>
        regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) := by
      unfold regularizedEulerKernel
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hb := regularizedEulerKernel_bounds a s y ha hs.le hy.1
    have hp : 0 ≤ (1 - y) ^ (a - 1) - 1 := sub_nonneg.mpr
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hy.2)
        (by linarith [hy.1]) (by linarith))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hp)]
    exact mul_le_mul_of_nonneg_right hb.2 hp
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (eulerCorrectionKernel_integrable a ha ha1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact (regularizedEulerKernel_tendsto a y hy.1).mul_const _
theorem regularizedEulerKernel_tail_tendsto (a : ℝ) (ha : 1 / 2 < a) :
    Tendsto (fun s : ℝ => ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y)
      (𝓝[>] 0) (𝓝 (1 / (2 * a - 1))) := by
  have H : Tendsto (fun s : ℝ => ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y)
      (𝓝[>] 0) (𝓝 (∫ y in Ioi (1 : ℝ), y ^ (-2 * a))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => y ^ (-2 * a))
    · apply Eventually.of_forall
      intro s
      have hm : Measurable (regularizedEulerKernel a s) := by
        unfold regularizedEulerKernel
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hb := regularizedEulerKernel_bounds a s y (by linarith) hs.le
        (zero_lt_one.trans hy)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
    · exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact regularizedEulerKernel_tendsto a y (zero_lt_one.trans hy)
  have he : (∫ y in Ioi (1 : ℝ), y ^ (-2 * a)) = 1 / (2 * a - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    rw [show -2 * a + 1 = -(2 * a - 1) by ring, div_neg, neg_div, neg_neg]
  rwa [he] at H
theorem regularizedEulerKernel_finite_part_tendsto (a : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun s : ℝ =>
      (∫ y in Ioo (0 : ℝ) 1,
        regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) -
      ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y)
      (𝓝[>] 0)
      (𝓝 (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a)) := by
  have H := (regularizedEulerKernel_correction_tendsto a (by linarith) ha1).sub
    (regularizedEulerKernel_tail_tendsto a ha)
  have hi : (∫ y in Ioo (0 : ℝ) 1, eulerCorrectionKernel a y) =
      ∫ y in (0 : ℝ)..1, eulerCorrectionKernel a y := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hi, eulerCorrectionKernel_integral a ha ha1] at H
  exact H
end EHP
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem euler_substitution_derivative (s t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => s * t / (1 - t)) (s / (1 - t) ^ 2) t := by
  convert! ((hasDerivAt_id t).const_mul s).div
    ((hasDerivAt_id t).const_sub 1) (sub_pos.mpr ht.2).ne' using 1
  congr 1
  ring
theorem euler_substitution_injOn (s : ℝ) (hs : 0 < s) :
    InjOn (fun t : ℝ => s * t / (1 - t)) (Ioo 0 1) := by
  intro t ht u hu h
  have H := (div_eq_div_iff (sub_pos.mpr ht.2).ne' (sub_pos.mpr hu.2).ne').mp h
  have he : s * t = s * u := by nlinarith [H]
  exact mul_left_cancel₀ hs.ne' he
theorem euler_substitution_image (s : ℝ) (hs : 0 < s) :
    (fun t : ℝ => s * t / (1 - t)) '' Ioo 0 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos (mul_pos hs ht.1) (sub_pos.mpr ht.2)
  · intro hy
    have hsy : 0 < s + y := add_pos hs hy
    refine ⟨y / (s + y), ⟨div_pos hy hsy, (div_lt_one hsy).mpr (by linarith)⟩, ?_⟩
    have hd : 1 - y / (s + y) ≠ 0 := by
      exact (sub_pos.mpr ((div_lt_one hsy).mpr (by linarith))).ne'
    field_simp [hs.ne', hsy.ne', hd]
    ring
theorem euler_substitution_kernel (a s t : ℝ) (hs : 0 < s)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    |s / (1 - t) ^ 2| * regularizedEulerKernel a s (s * t / (1 - t)) =
      s ^ (1 - 2 * a) * (t ^ (-a) * (1 - t) ^ (2 * a - 2)) := by
  have hd : 0 < 1 - t := sub_pos.mpr ht.2
  have hsy : s + s * t / (1 - t) = s / (1 - t) := by
    field_simp
    ring
  have hr (x : ℝ) (hx : 0 ≤ x) : (x / (1 - t)) ^ (-a) = x ^ (-a) * (1 - t) ^ a := by
    rw [Real.div_rpow hx hd.le, Real.rpow_neg hd.le, div_inv_eq_mul]
  rw [abs_of_pos (div_pos hs (sq_pos_of_pos hd)), regularizedEulerKernel, hsy,
    hr (s * t) (mul_nonneg hs.le ht.1.le), hr s hs.le,
    Real.mul_rpow hs.le ht.1.le]
  have he₁ : s ^ (1 - 2 * a) = s * (s ^ (-a) * s ^ (-a)) := by
    rw [← Real.rpow_add hs, mul_comm s, ← Real.rpow_add_one hs.ne']
    congr 1
    ring
  have he₂ : (1 - t) ^ (2 * a - 2) =
      ((1 - t) ^ a * (1 - t) ^ a) / (1 - t) ^ 2 := by
    rw [Real.rpow_sub hd, Real.rpow_two, ← Real.rpow_add hd]
    congr 2
    ring
  rw [he₁, he₂]
  ring
theorem regularizedEulerKernel_integrable_Ioi (a s : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) (hs : 0 < s) :
    IntegrableOn (regularizedEulerKernel a s) (Ioi 0) := by
  rw [← euler_substitution_image s hs]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (euler_substitution_derivative s t ht).hasDerivWithinAt)
    (euler_substitution_injOn s hs) (regularizedEulerKernel a s)).mpr
  have hb := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (realBetaIntegral_convergent (1 - a) (2 * a - 1) (by linarith) (by linarith))
  apply (hb.const_mul (s ^ (1 - 2 * a))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [smul_eq_mul, show 1 - a - 1 = -a by ring,
    show 2 * a - 1 - 1 = 2 * a - 2 by ring] using (euler_substitution_kernel a s t hs ht).symm
theorem regularizedEulerKernel_integral_Ioi (a s : ℝ)
    (_ha : 1 / 2 < a) (_ha1 : a < 1) (hs : 0 < s) :
    (∫ y in Ioi (0 : ℝ), regularizedEulerKernel a s y) =
      s ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1) := by
  rw [← euler_substitution_image s hs,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (euler_substitution_derivative s t ht).hasDerivWithinAt)
      (euler_substitution_injOn s hs)]
  have he : (∫ t in Ioo (0 : ℝ) 1,
      |s / (1 - t) ^ 2| • regularizedEulerKernel a s (s * t / (1 - t))) =
      ∫ t in Ioo (0 : ℝ) 1,
        s ^ (1 - 2 * a) * (t ^ (-a) * (1 - t) ^ (2 * a - 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact euler_substitution_kernel a s t hs ht
  rw [he, integral_const_mul, realBetaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 2
  funext t
  rw [show 1 - a - 1 = -a by ring, show 2 * a - 1 - 1 = 2 * a - 2 by ring]
end EHP
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def shiftedEulerIntegral (a s : ℝ) : ℝ :=
  ∫ y in Ioo (0 : ℝ) 1, regularizedEulerKernel a s y * (1 - y) ^ (a - 1)
theorem regularizedEulerCorrection_integrable (a s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hs : 0 ≤ s) :
    IntegrableOn (fun y : ℝ =>
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) (Ioo 0 1) := by
  have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (eulerCorrectionKernel_integrable a ha ha1)
  have hm : Measurable (fun y : ℝ =>
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) := by
    unfold regularizedEulerKernel
    fun_prop
  apply hg.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hb := regularizedEulerKernel_bounds a s y ha hs hy.1
  have hp : 0 ≤ (1 - y) ^ (a - 1) - 1 := sub_nonneg.mpr
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hy.2)
      (by linarith [hy.1]) (by linarith))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 hp)]
  exact mul_le_mul_of_nonneg_right hb.2 hp
theorem shiftedEulerIntegral_integrable (a s : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => regularizedEulerKernel a s y * (1 - y) ^ (a - 1))
      (Ioo 0 1) := by
  have hk := (regularizedEulerKernel_integrable_Ioi a s ha ha1 hs).mono_set
    (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hy => hy.1)
  have hg := regularizedEulerCorrection_integrable a s (by linarith) ha1 hs.le
  convert! hk.add hg using 1
  funext y
  change regularizedEulerKernel a s y * (1 - y) ^ (a - 1) =
    regularizedEulerKernel a s y + regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)
  ring
theorem shiftedEulerIntegral_regularization (a s : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) (hs : 0 < s) :
    shiftedEulerIntegral a s - s ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1) =
      (∫ y in Ioo (0 : ℝ) 1,
        regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) -
      ∫ y in Ioi (1 : ℝ), regularizedEulerKernel a s y := by
  have hk := regularizedEulerKernel_integrable_Ioi a s ha ha1 hs
  have hk₀ := hk.mono_set (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun _ hy => hy.1)
  have hJ := shiftedEulerIntegral_integrable a s ha ha1 hs
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hk zero_le_one
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hsplit
  have hdiff : (∫ y in Ioo (0 : ℝ) 1,
      regularizedEulerKernel a s y * ((1 - y) ^ (a - 1) - 1)) =
      shiftedEulerIntegral a s - ∫ y in Ioo (0 : ℝ) 1, regularizedEulerKernel a s y := by
    simp_rw [mul_sub, mul_one]
    rw [integral_sub hJ hk₀]
    rfl
  rw [hdiff, ← regularizedEulerKernel_integral_Ioi a s ha ha1 hs]
  linarith
theorem shiftedEulerIntegral_finite_part (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun s : ℝ => shiftedEulerIntegral a s -
      s ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1)) (𝓝[>] 0)
      (𝓝 (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a)) := by
  apply (regularizedEulerKernel_finite_part_tendsto a ha ha1).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedEulerIntegral_regularization a s ha ha1 hs).symm
end EHP
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
def eulerIntegral (a u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a
theorem eulerIntegral_shift (a u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
    eulerIntegral a u = u ^ (-a) * shiftedEulerIntegral a ((1 - u) / u) := by
  have H := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a)
    (a := (0 : ℝ)) (b := 1) 1
  simp only [sub_self, sub_zero] at H
  rw [eulerIntegral, ← H, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, shiftedEulerIntegral, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only
  have hs : 0 < (1 - u) / u := div_pos (sub_pos.mpr hu1) hu
  have he : 1 - u * (1 - y) = u * ((1 - u) / u + y) := by field_simp; ring
  rw [show 1 - (1 - y) = y by ring, he,
    Real.mul_rpow hu.le (add_pos hs hy.1).le,
    regularizedEulerKernel, Real.rpow_neg hu.le,
    Real.rpow_neg (add_pos hs hy.1).le]
  ring
theorem rpow_singular_difference_tendsto (x k : ℝ) (hx : x < 1) :
    Tendsto (fun u : ℝ => (1 - u) ^ (-x) * (u ^ k - 1)) (𝓝[<] 1) (𝓝 0) := by
  have hd : HasDerivAt (fun u : ℝ => u ^ k) k 1 := by
    simpa only [Real.one_rpow, mul_one] using
      Real.hasDerivAt_rpow_const (p := k) (x := (1 : ℝ)) (Or.inl one_ne_zero)
  have hs := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
  have hp : Tendsto (fun u : ℝ => (1 - u) ^ (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => (1 - u) ^ (1 - x)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    simpa only [sub_self, Real.zero_rpow (by linarith : 1 - x ≠ 0)] using
      hc.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have H := hp.neg.mul hs
  simp only [neg_zero, zero_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have ht : 0 < 1 - u := sub_pos.mpr hu
  rw [slope_def_field, Real.one_rpow]
  have he : (1 - u) ^ (1 - x) = (1 - u) ^ (-x) * (1 - u) := by
    rw [← Real.rpow_add_one ht.ne']
    congr 1
    ring
  rw [he]
  have hne : u - 1 ≠ 0 := by linarith [show u < 1 from hu]
  field_simp [hne]
  ring
theorem euler_shift_parameter_tendsto :
    Tendsto (fun u : ℝ => (1 - u) / u) (𝓝[<] 1) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun u : ℝ => (1 - u) / u) 1 :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
    simpa using hc.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u hu hu0
    exact div_pos (sub_pos.mpr hu) hu0
theorem eulerIntegral_finite_part (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun u : ℝ => eulerIntegral a u -
      (1 - u) ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1)) (𝓝[<] 1)
      (𝓝 (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a)) := by
  have H₁ := (shiftedEulerIntegral_finite_part a ha ha1).comp euler_shift_parameter_tendsto
  have hp : Tendsto (fun u : ℝ => u ^ (-a)) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun u : ℝ => u ^ (-a)) 1 :=
      continuousAt_id.rpow_const (Or.inl one_ne_zero)
    simpa only [Real.one_rpow] using hc.tendsto.mono_left
      (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have H₂ := (rpow_singular_difference_tendsto (2 * a - 1) (a - 1) (by linarith)).mul_const
    (realBetaIntegral (1 - a) (2 * a - 1))
  have H := (hp.mul H₁).add H₂
  simp only [one_mul, zero_mul, add_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u hu hu0
  have ht : 0 < 1 - u := sub_pos.mpr hu
  have he : u ^ (-a) * ((1 - u) / u) ^ (1 - 2 * a) =
      (1 - u) ^ (1 - 2 * a) * u ^ (a - 1) := by
    rw [Real.div_rpow ht.le hu0.le, div_eq_mul_inv, ← Real.rpow_neg hu0.le]
    calc
      u ^ (-a) * ((1 - u) ^ (1 - 2 * a) * u ^ (-(1 - 2 * a))) =
          (1 - u) ^ (1 - 2 * a) * (u ^ (-a) * u ^ (-(1 - 2 * a))) := by ring
      _ = _ := by rw [← Real.rpow_add hu0]; congr 2; ring
  dsimp only [Function.comp_apply]
  rw [eulerIntegral_shift a u hu0 hu]
  rw [show -(2 * a - 1) = 1 - 2 * a by ring]
  rw [mul_sub, ← mul_assoc, he]
  ring
end EHP
end
end
section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace EHP
theorem eulerIntegral_integrable (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    IntervalIntegrable
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) volume 0 1 := by
  have hb := realBetaIntegral_convergent a (1 - a) ha (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hb ⊢
  rw [show 1 - a - 1 = -a by ring] at hb
  have hm : Measurable (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) := by
    fun_prop
  apply (hb.const_mul ((1 - u) ^ (-a))).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 := mul_nonneg (Real.rpow_nonneg ht.1.le (a - 1))
    (Real.rpow_nonneg (sub_pos.mpr ht.2).le (-a))
  have hut : u * t ≤ u := mul_le_of_le_one_right hu ht.2.le
  have hd : 0 < 1 - u * t := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht0 (Real.rpow_nonneg hd.le _)),
    div_eq_mul_inv, ← Real.rpow_neg hd.le]
  calc
    _ ≤ (t ^ (a - 1) * (1 - t) ^ (-a)) * (1 - u) ^ (-a) := by
      apply mul_le_mul_of_nonneg_left _ ht0
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu1) (by linarith) (by linarith)
    _ = _ := mul_comm _ _
theorem hypergeometricSquareSeries_finite (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) : hypergeometricSquareSeries a u ≠ ⊤ := by
  have he := hypergeometricSquareSeries_euler a u ha ha1 hu hu1
  have hi := ofReal_integral_eq_lintegral_ofReal (eulerIntegral_integrable a u ha ha1 hu hu1).1
    (show 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) from by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hd : 0 < 1 - u * t := by
          linarith [mul_le_of_le_one_right hu ht.2]
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)) (Real.rpow_nonneg hd.le _))
  rw [← hi] at he
  intro h
  have hb : ENNReal.ofReal (realBetaIntegral a (1 - a)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (realBetaIntegral_pos a (1 - a) ha (by linarith))).ne'
  rw [h, ENNReal.mul_top hb] at he
  exact ENNReal.ofReal_ne_top he
theorem hypergeometricSquareSeries_toReal (a u : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) :
    (hypergeometricSquareSeries a u).toReal = eulerIntegral a u / realBetaIntegral a (1 - a) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hd : 0 < 1 - u * t := by linarith [mul_le_of_le_one_right hu ht.2]
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)) (Real.rpow_nonneg hd.le _)
  have hJ : 0 ≤ eulerIntegral a u := by
    rw [eulerIntegral, intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg_of_ae hnonneg
  have hb := realBetaIntegral_pos a (1 - a) ha (by linarith)
  have he := hypergeometricSquareSeries_euler a u ha ha1 hu hu1
  rw [← ofReal_integral_eq_lintegral_ofReal
    (eulerIntegral_integrable a u ha ha1 hu hu1).1 hnonneg] at he
  have hi : (∫ t in Ioc (0 : ℝ) 1,
      t ^ (a - 1) * (1 - t) ^ (-a) / (1 - u * t) ^ a) = eulerIntegral a u := by
    rw [eulerIntegral, intervalIntegral.integral_of_le zero_le_one]
  rw [hi] at he
  have H := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ, ENNReal.toReal_ofReal hb.le] at H
  apply (eq_div_iff hb.ne').mpr
  simpa only [mul_comm] using H.symm
theorem beta_leading_ratio (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    realBetaIntegral (1 - a) (2 * a - 1) / realBetaIntegral a (1 - a) =
      Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1 - a := by linarith
  rw [realBetaIntegral_eq_gamma _ _ hb0 (by linarith), realBetaIntegral_eq_gamma _ _ ha0 hb0,
    show 1 - a + (2 * a - 1) = a by ring, show a + (1 - a) = 1 by ring, Real.Gamma_one]
  field_simp [(Real.Gamma_pos_of_pos ha0).ne', (Real.Gamma_pos_of_pos hb0).ne']
theorem beta_finite_part_ratio (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    (-(1 - a) / (2 * a - 1) * realBetaIntegral (2 - 2 * a) a) /
        realBetaIntegral a (1 - a) =
      Real.Gamma (1 - 2 * a) / Real.Gamma (1 - a) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1 - a := by linarith
  have hx0 : 2 * a - 1 ≠ 0 := by linarith
  have hnx0 : 1 - 2 * a ≠ 0 := by linarith
  rw [realBetaIntegral_eq_gamma _ _ (by linarith) ha0, realBetaIntegral_eq_gamma _ _ ha0 hb0,
    show 2 - 2 * a + a = (1 - a) + 1 by ring,
    show 2 - 2 * a = (1 - 2 * a) + 1 by ring,
    show a + (1 - a) = 1 by ring,
    Real.Gamma_add_one hb0.ne', Real.Gamma_add_one hnx0, Real.Gamma_one]
  field_simp [hb0.ne', hx0, (Real.Gamma_pos_of_pos ha0).ne', (Real.Gamma_pos_of_pos hb0).ne']
  ring_nf
  field_simp [show -1 + a * 2 ≠ 0 by linarith]
  ring
theorem hypergeometricSquareSeries_finite_part (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun u : ℝ => (hypergeometricSquareSeries a u).toReal -
      (1 - u) ^ (1 - 2 * a) * (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2))
      (𝓝[<] 1) (𝓝 (Real.Gamma (1 - 2 * a) / Real.Gamma (1 - a) ^ 2)) := by
  have H := (eulerIntegral_finite_part a ha ha1).div_const (realBetaIntegral a (1 - a))
  rw [beta_finite_part_ratio a ha ha1] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u hu hu0
  rw [sub_div, mul_div_assoc, beta_leading_ratio a ha ha1,
    hypergeometricSquareSeries_toReal a u (by linarith) ha1 hu0.le hu]
end EHP
end
end
section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace EHP
theorem hypergeometricSquareSeries_scaled_limit (a : ℝ) (ha : 1 / 2 < a) (ha1 : a < 1) :
    Tendsto (fun u : ℝ => (1 - u) ^ (2 * a - 1) * (hypergeometricSquareSeries a u).toReal)
      (𝓝[<] 1) (𝓝 (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2)) := by
  have hp : Tendsto (fun u : ℝ => (1 - u) ^ (2 * a - 1)) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => (1 - u) ^ (2 * a - 1)) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
    simpa only [sub_self, Real.zero_rpow (by linarith : 2 * a - 1 ≠ 0)] using
      hc.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have H := (hp.mul (hypergeometricSquareSeries_finite_part a ha ha1)).add_const
    (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2)
  simp only [zero_mul, zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hcancel : (1 - u) ^ (2 * a - 1) * (1 - u) ^ (1 - 2 * a) = 1 := by
    rw [← Real.rpow_add (sub_pos.mpr (show u < 1 from hu)), show (2 * a - 1) + (1 - 2 * a) = 0 by ring,
      Real.rpow_zero]
  rw [mul_sub, ← mul_assoc, hcancel, one_mul, sub_add_cancel]
theorem square_tendsto_one_left :
    Tendsto (fun r : ℝ => r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
    simpa only [one_pow] using (hc.tendsto (1 : ℝ)).mono_left
      (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr0
    change r ^ 2 < 1
    nlinarith [show r < 1 from hr]
theorem degree_hypergeometric_parameter (n : ℕ) (hn : 2 ≤ n) :
    1 / 2 < ((n : ℝ) + 1) / (2 * n) ∧
    ((n : ℝ) + 1) / (2 * n) < 1 ∧
    2 * (((n : ℝ) + 1) / (2 * n)) - 1 = (n : ℝ)⁻¹ := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  refine ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem modelCoefficientMass_eq_hypergeometric (n : ℕ) (r : ℝ) :
    modelCoefficientMass n r = ENNReal.ofReal (2 * Real.pi) *
      hypergeometricSquareSeries (((n : ℝ) + 1) / (2 * n)) (r ^ 2) := by
  rw [modelCoefficientMass, hypergeometricSquareSeries, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  have hpow : 0 ≤ r ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) k
  rw [← ENNReal.ofReal_mul hpow,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  unfold modelSourceCoefficient pochhammerCoefficient
  congr 1
  rw [← pow_mul]
  ring
theorem power_model_length_hypergeometric (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    length (X ^ n - C (r : ℂ)) = ENNReal.ofReal
      (2 * Real.pi * ((1 - r ^ 2) ^ ((n : ℝ)⁻¹) *
        (hypergeometricSquareSeries (((n : ℝ) + 1) / (2 * n)) (r ^ 2)).toReal)) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have hf := hypergeometricSquareSeries_finite (((n : ℝ) + 1) / (2 * n)) (r ^ 2)
    (by linarith) ha1 (sq_nonneg _) (by nlinarith)
  rw [power_model_length_series n hn r hr hr1]
  change ENNReal.ofReal ((1 - r ^ 2) ^ ((n : ℝ)⁻¹)) * modelCoefficientMass n r = _
  rw [modelCoefficientMass_eq_hypergeometric, ← ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_mul Real.two_pi_pos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2) _)]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring
theorem continuous_length_power_sub_real (n : ℕ) (hn : 0 < n) :
    Continuous (fun r : ℝ => length (X ^ n - C (r : ℂ))) := by
  apply continuousOn_univ.mp
  apply continuousOn_length_of_coefficients _ univ n hn
  · intro r hr
    exact monic_X_pow_sub_C _ hn.ne'
  · intro r hr
    exact natDegree_X_pow_sub_C (r : ℂ)
  · intro j
    simp only [coeff_sub, coeff_C]
    split_ifs <;> fun_prop
theorem length_model_gamma (n : ℕ) (hn : 2 ≤ n) :
    length (model n) = ENNReal.ofReal
      (2 * Real.pi * (Real.Gamma ((n : ℝ)⁻¹) /
        Real.Gamma (((n : ℝ) + 1) / (2 * n)) ^ 2)) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have H := (hypergeometricSquareSeries_scaled_limit (((n : ℝ) + 1) / (2 * n)) ha ha1).comp
    square_tendsto_one_left
  simp only [Function.comp_def, hx] at H
  have H' := ENNReal.tendsto_ofReal (H.const_mul (2 * Real.pi))
  have hL : Tendsto (fun r : ℝ => length (X ^ n - C (r : ℂ))) (𝓝[<] 1)
      (𝓝 (length (model n))) := by
    simpa only [ofReal_one, C_1, model] using
      (continuous_length_power_sub_real n (by omega) |>.tendsto 1).mono_left
        (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  apply tendsto_nhds_unique hL
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr0
  exact (power_model_length_hypergeometric n hn r hr0 hr).symm
end EHP
end
end
