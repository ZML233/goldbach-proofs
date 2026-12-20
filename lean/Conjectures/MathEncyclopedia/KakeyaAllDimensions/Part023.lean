import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part010
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part013
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part014
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part015

noncomputable section WrapFile1480
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyBilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyBilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyTrilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyTrilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure BoundaryLiftRegularization (ℓ : E →L[ℝ] ℝ) (α : ℝ) where
  s : E → ℝ
  b : E → ℝ
  D : E → E →L[ℝ] ℝ
  DD : E → E →L[ℝ] E →L[ℝ] ℝ
  DDD : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ
  M : ℝ
  H : ℝ
  C0 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  nonneg_M : 0 ≤ M
  nonneg_H : 0 ≤ H
  nonneg_C0 : 0 ≤ C0
  nonneg_C1 : 0 ≤ C1
  nonneg_C2 : 0 ≤ C2
  nonneg_C3 : 0 ≤ C3
  bounded : ∀ x, |s x| ≤ M
  holder : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α
  error : ∀ x, |s x - b x| ≤ C0 * |ℓ x| ^ α
  deriv_s : ∀ x, ℓ x ≠ 0 → HasFDerivAt s (D x) x
  deriv_D : ∀ x, ℓ x ≠ 0 → HasFDerivAt D (DD x) x
  deriv_DD : ∀ x, ℓ x ≠ 0 → HasFDerivAt DD (DDD x) x
  bound_D : ∀ x, ℓ x ≠ 0 → ‖D x‖ ≤ C1 * |ℓ x| ^ (α - 1)
  bound_DD : ∀ x, ℓ x ≠ 0 → ‖DD x‖ ≤ C2 * |ℓ x| ^ (α - 2)
  bound_DDD : ∀ x, ℓ x ≠ 0 → ‖DDD x‖ ≤ C3 * |ℓ x| ^ (α - 3)

namespace BoundaryLiftRegularization

variable {ℓ : E →L[ℝ] ℝ} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def value (a : BoundaryLiftRegularization ℓ α) (x : E) : ℝ := (ℓ x) ^ 2 / 2 * a.s x
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def first (a : BoundaryLiftRegularization ℓ α) := liftFirstJet ℓ a.s a.D
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def second (a : BoundaryLiftRegularization ℓ α) := liftSecondJet ℓ a.s a.D a.DD
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderConstant (a : BoundaryLiftRegularization ℓ α) : ℝ :=
  (3 * a.C1 + 3 * a.C2 + a.C3 / 2) +
    (a.C0 + 2 * a.C1 + a.C2 / 2) * ((2 : ℝ) ^ α + (3 : ℝ) ^ α) + a.H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (x : E) : HasFDerivAt a.value (a.first x) x := by
  by_cases hx : ℓ x = 0
  · have h := hasFDerivAt_quadraticLift_boundary ℓ hℓ a.s a.nonneg_M a.bounded hx
    change HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * a.s y) (liftFirstJet ℓ a.s a.D x) x
    rw [liftFirstJet_boundary ℓ a.s a.D hx]
    exact h
  · exact hasFDerivAt_quadraticLift ℓ a.s a.D x (a.deriv_s x hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.first x - ℓ x • (a.b x • ℓ)‖ ≤ (a.C0 + a.C1 / 2) * |ℓ x| ^ (1 + α) := by
  by_cases hx : ℓ x = 0
  · simp [BoundaryLiftRegularization.first, hx,
      Real.zero_rpow (by linarith : 1 + α ≠ 0)]
  · exact liftFirstJet_scale_error ℓ hℓ a.s a.D x (a.b x) hx
      (a.error x) (a.bound_D x hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_first (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) : HasFDerivAt a.first (a.second x) x := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    have hd := hasFDerivAt_boundary_firstJet ℓ hℓ a.first (fun y ↦ a.b y • ℓ)
      hα (add_nonneg a.nonneg_C0 (div_nonneg a.nonneg_C1 (by norm_num)))
      a.nonneg_H (holder_smul_fixed a.b a.holder ℓ hℓ) (a.first_error hℓ hα) hx
    convert! hd using 1
    ext v w
    simp [BoundaryLiftRegularization.second, liftSecondJet_boundary ℓ a.s a.D a.DD hx, hb,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  · exact hasFDerivAt_liftFirstJet ℓ a.s a.D a.DD x (a.deriv_s x hx) (a.deriv_D x hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_error (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (x : E) :
    ‖a.second x - a.b x • ℓ.smulRight ℓ‖ ≤
      (a.C0 + 2 * a.C1 + a.C2 / 2) * |ℓ x| ^ α := by
  by_cases hx : ℓ x = 0
  · have hb := eq_boundary_of_scale_error ℓ a.s a.b hα a.error hx
    simp [BoundaryLiftRegularization.second, hb, hx,
      Real.zero_rpow hα.ne']
  · exact liftSecondJet_scale_error ℓ hℓ a.s a.D a.DD x (a.b x) hx
      (a.error x) (a.bound_D x hx) (a.bound_DD x hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_holder (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) (x y : E) :
    ‖a.second x - a.second y‖ ≤ a.holderConstant * ‖x - y‖ ^ α := by
  apply holder_of_boundary_jet_and_derivative ℓ hℓ a.second
    (fun z ↦ a.b z • ℓ.smulRight ℓ) hα hαone
    (add_nonneg (add_nonneg a.nonneg_C0 (mul_nonneg (by norm_num) a.nonneg_C1))
      (div_nonneg a.nonneg_C2 (by norm_num))) a.nonneg_H
    (add_nonneg (add_nonneg (mul_nonneg (by norm_num) a.nonneg_C1)
      (mul_nonneg (by norm_num) a.nonneg_C2)) (div_nonneg a.nonneg_C3 (by norm_num)))
    (a.second_error hℓ hα)
    (holder_smul_fixed a.b a.holder (ℓ.smulRight ℓ) (norm_normalTensor_le ℓ hℓ))
  · intro z hz
    exact differentiableAt_liftSecondJet ℓ a.s a.D a.DD a.DDD z
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
  · intro z hz
    exact liftSecondJet_derivative_scale_bound ℓ hℓ a.s a.D a.DD a.DDD z hz
      (a.deriv_s z hz) (a.deriv_D z hz) (a.deriv_DD z hz)
      (a.bound_D z hz) (a.bound_DD z hz) (a.bound_DDD z hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) (hαone : α < 1) : ContDiff ℝ 2 a.value := by
  exact contDiff_two_of_derivative_fields a.value a.first a.second
    (a.hasFDerivAt_value hℓ) (a.hasFDerivAt_first hℓ hα)
    (continuous_of_real_holder_bound a.second hα (a.second_holder hℓ hα hαone))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1) :
    fderiv ℝ a.value = a.first := funext (fun x ↦ (a.hasFDerivAt_value hℓ x).fderiv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_fderiv_value (a : BoundaryLiftRegularization ℓ α) (hℓ : ‖ℓ‖ ≤ 1)
    (hα : 0 < α) : fderiv ℝ (fderiv ℝ a.value) = a.second := by
  rw [a.fderiv_value hℓ]
  exact funext (fun x ↦ (a.hasFDerivAt_first hℓ hα x).fderiv)

end BoundaryLiftRegularization
end OAI.Analysis.PDE.Schauder
end
end WrapFile1480

noncomputable section WrapFile0064
namespace OAI.Analysis.Fourier.Radial

open MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_integral_le_maximal_mul_measure (μ : Measure X) (f : X → ℝ≥0∞)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    (x : X) (r : ℝ) :
    (∫⁻ y in ball x r, f y ∂μ) ≤ OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * μ (ball x r) := by
  by_cases hr : 0 < r
  · have h : OAI.Analysis.Fourier.SquareFunction.ballAverage μ f (x, r) ≤ OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x :=
      le_iSup_of_le (x, r) (le_iSup_of_le (mem_ball_self hr) le_rfl)
    exact (ENNReal.div_le_iff_le_mul (.inl (hball x r hr).1) (.inl (hball x r hr).2)).mp h
  · simp [ball_eq_empty.mpr (le_of_not_gt hr)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_radial_tail_eq_ball_integrals
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) =
      ∫⁻ r : ℝ, k r * (∫⁻ y in ball x r, f y ∂μ) := by
  let F : X × ℝ → ℝ≥0∞ := {z | dist z.1 x < z.2}.indicator (fun z => f z.1 * k z.2)
  have hF : Measurable F := ((hf.comp measurable_fst).mul (hk.comp measurable_snd)).indicator
    (measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_fst)
      measurable_snd)
  have hleft (y : X) : (∫⁻ r : ℝ, F (y, r)) = f y * ∫⁻ r in Ioi (dist y x), k r := by
    change (∫⁻ r : ℝ, (Ioi (dist y x)).indicator (fun r => f y * k r) r) = _
    rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hk]
  have hright (r : ℝ) : (∫⁻ y, F (y, r) ∂μ) = k r * ∫⁻ y in ball x r, f y ∂μ := by
    change (∫⁻ y, (ball x r).indicator (fun y => f y * k r) y ∂μ) = _
    rw [lintegral_indicator isOpen_ball.measurableSet, lintegral_mul_const _ hf, mul_comm]
  calc
    _ = ∫⁻ y, (∫⁻ r : ℝ, F (y, r)) ∂μ := by simp_rw [hleft]
    _ = ∫⁻ r : ℝ, ∫⁻ y, F (y, r) ∂μ :=
      lintegral_lintegral_swap (μ := μ) (ν := volume) (f := fun y r => F (y, r)) hF.aemeasurable
    _ = _ := by simp_rw [hright]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_radial_tail_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ r : ℝ, k r * μ (ball x r) := by
  rw [integral_radial_tail_eq_ball_integrals μ hf hk x]
  have hm : Measurable (fun r : ℝ => μ (ball x r)) :=
    (show Monotone (fun r : ℝ => μ (ball x r)) from
      fun r s hrs => measure_mono (ball_subset_ball hrs)).measurable
  calc
    _ ≤ ∫⁻ r : ℝ, k r * (OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * μ (ball x r)) := by
      apply lintegral_mono
      intro r
      exact mul_le_mul_right (ball_integral_le_maximal_mul_measure μ f hball x r) _
    _ = ∫⁻ r : ℝ, OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * (k r * μ (ball x r)) := by
      apply lintegral_congr
      intro r
      ac_rfl
    _ = _ := lintegral_const_mul _ (hk.mul hm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_radial_tail_le_maximal_mul_mass
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    {k : ℝ → ℝ≥0∞} (hk : Measurable k)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞) (x : X) :
    (∫⁻ y, f y * (∫⁻ r in Ioi (dist y x), k r) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, (∫⁻ r in Ioi (dist y x), k r) ∂μ := by
  have he := integral_radial_tail_eq_ball_integrals μ (f := fun _ => 1) measurable_const hk x
  simp only [one_mul, setLIntegral_one] at he
  rw [he]
  exact integral_radial_tail_le_maximal μ hf hk hball x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_radial_tail {q d : ℝ} (hq : 0 < q) (hd : 0 ≤ d) :
    (∫⁻ r in Ioi d, ENNReal.ofReal (q * (r + 1) ^ (-q - 1))) =
      ENNReal.ofReal ((d + 1) ^ (-q)) := by
  have hi : IntegrableOn (fun r : ℝ => q * (r + 1) ^ (-q - 1)) (Ioi d) :=
    (integrableOn_add_rpow_Ioi_of_lt (by linarith : -q - 1 < -1)
      (by linarith : -(1 : ℝ) < d)).const_mul q
  have hn : ∀ᵐ r : ℝ ∂volume.restrict (Ioi d), 0 ≤ q * (r + 1) ^ (-q - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : d < r := hr
    exact mul_nonneg hq.le (Real.rpow_nonneg (by linarith : 0 ≤ r + 1) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  have hder : ∀ r ∈ Ici d, HasDerivAt (fun t : ℝ => -(t + 1) ^ (-q))
      (q * (r + 1) ^ (-q - 1)) r := by
    intro r hr
    have hr' : d ≤ r := hr
    convert! (((hasDerivAt_id r).add_const 1).rpow_const
      (p := -q) (Or.inl (by linarith : r + 1 ≠ 0))).neg using 1 ;
      simp only [id_eq] ; ring
  have ht : Filter.Tendsto (fun t : ℝ => -(t + 1) ^ (-q)) Filter.atTop (nhds 0) := by
    simpa only [neg_zero, Function.comp_def, id_eq] using ((tendsto_rpow_neg_atTop hq).comp
      (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)).neg
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi ht
  simpa only [zero_sub, neg_neg] using congrArg ENNReal.ofReal he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_polynomial_kernel_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    {q : ℝ} (hq : 0 < q) (x : X) :
    (∫⁻ y, f y * ENNReal.ofReal ((dist y x + 1) ^ (-q)) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, ENNReal.ofReal ((dist y x + 1) ^ (-q)) ∂μ := by
  have hk : Measurable (fun r : ℝ => ENNReal.ofReal (q * (r + 1) ^ (-q - 1))) :=
    (measurable_const.mul ((measurable_id.add_const 1).pow_const _)).ennreal_ofReal
  have h := integral_radial_tail_le_maximal_mul_mass μ hf hk hball x
  simpa only [polynomial_radial_tail hq dist_nonneg] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_radial_tail_scaled {q d a : ℝ}
    (hq : 0 < q) (hd : 0 ≤ d) (ha : 0 < a) :
    (∫⁻ r in Ioi d, ENNReal.ofReal (a * q * (a * r + 1) ^ (-q - 1))) =
      ENNReal.ofReal ((a * d + 1) ^ (-q)) := by
  have hder : ∀ r ∈ Ici d, HasDerivAt (fun t : ℝ => -(a * t + 1) ^ (-q))
      (a * q * (a * r + 1) ^ (-q - 1)) r := by
    intro r hr
    have hr' : d ≤ r := hr
    have hbase : a * r + 1 ≠ 0 := ne_of_gt (by nlinarith : 0 < a * r + 1)
    convert! (((hasDerivAt_id r).const_mul a |>.add_const 1).rpow_const
      (p := -q) (Or.inl hbase)).neg using 1 ; simp only [id_eq] ; ring
  have ht : Filter.Tendsto (fun t : ℝ => -(a * t + 1) ^ (-q)) Filter.atTop (nhds 0) := by
    simpa only [neg_zero, Function.comp_def, id_eq] using ((tendsto_rpow_neg_atTop hq).comp
      (Filter.tendsto_atTop_add_const_right _ 1 (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id))).neg
  have hn : ∀ r ∈ Ioi d, 0 ≤ a * q * (a * r + 1) ^ (-q - 1) := by
    intro r hr
    have hr' : d < r := hr
    exact mul_nonneg (mul_nonneg ha.le hq.le) (Real.rpow_nonneg (by nlinarith) _)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder hn ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hn r hr)]
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi ht
  simpa only [zero_sub, neg_neg] using congrArg ENNReal.ofReal he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_scaled_polynomial_kernel_le_maximal
    (μ : Measure X) [SFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f)
    (hball : ∀ x r, 0 < r → μ (ball x r) ≠ 0 ∧ μ (ball x r) ≠ ∞)
    {q a : ℝ} (hq : 0 < q) (ha : 0 < a) (x : X) :
    (∫⁻ y, f y * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) ∂μ) ≤
      OAI.Analysis.Fourier.SquareFunction.ballMaximal μ f x * ∫⁻ y, ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) ∂μ := by
  have hk : Measurable (fun r : ℝ => ENNReal.ofReal (a * q * (a * r + 1) ^ (-q - 1))) :=
    (measurable_const.mul (((measurable_const.mul measurable_id).add_const 1).pow_const _)).ennreal_ofReal
  have h := integral_radial_tail_le_maximal_mul_mass μ hf hk hball x
  simpa only [polynomial_radial_tail_scaled hq dist_nonneg ha] using h

end OAI.Analysis.Fourier.Radial
end WrapFile0064

noncomputable section WrapFile0065
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def polynomialKernelMass (n : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Space n, ENNReal.ofReal ((‖z‖ + 1) ^ (-q))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomialKernelMass_lt_top {n : ℕ} {q : ℝ} (hq : (n : ℝ) < q) :
    polynomialKernelMass n q < ∞ := by
  have hi : Integrable (fun z : Space n => (‖z‖ + 1) ^ (-q)) := by
    simpa only [Space, finrank_euclideanSpace, Fintype.card_fin, add_comm] using
      (integrable_one_add_norm (E := Space n) (r := q) (by simpa [Space] using hq))
  have h := hi.hasFiniteIntegral
  change (∫⁻ z : Space n, ‖(‖z‖ + 1) ^ (-q)‖ₑ) < ∞ at h
  simpa only [polynomialKernelMass, Real.enorm_eq_ofReal
    (Real.rpow_nonneg (by positivity : 0 ≤ ‖(_ : Space n)‖ + 1) (-q))] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_kernel_mass_scaling {n : ℕ} {a : ℝ} (ha : 0 < a)
    (q : ℝ) (x : Space n) :
    (∫⁻ y : Space n, ENNReal.ofReal ((a * dist y x + 1) ^ (-q))) =
      ENNReal.ofReal ((a ^ n)⁻¹) * polynomialKernelMass n q := by
  let F : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal ((‖z‖ + 1) ^ (-q))
  have hF : Measurable F :=
    ((continuous_norm.measurable.add_const 1).pow_const _).ennreal_ofReal
  calc
    _ = ∫⁻ z : Space n, ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q)) := by
      simpa only [dist_eq_norm] using
        lintegral_sub_right_eq_self (μ := volume)
          (fun z : Space n => ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q))) x
    _ = ∫⁻ z : Space n, F (a • z) := by
      simp only [F, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    _ = ∫⁻ z : Space n, F z ∂Measure.map (fun z : Space n => a • z) volume :=
      (lintegral_map hF (measurable_const_smul a)).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure]
      simp only [Space, finrank_euclideanSpace, Fintype.card_fin,
        abs_of_pos (inv_pos.mpr (pow_pos ha n)), smul_eq_mul]
      rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_polynomial_kernel_le_maximal {n : ℕ} {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) {f : Space n → ℝ≥0∞} (hf : Measurable f) (x : Space n) :
    (∫⁻ y, f y * (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) ≤
      polynomialKernelMass n q * ballMaximal volume f x := by
  have h := OAI.Analysis.Fourier.Radial.integral_scaled_polynomial_kernel_le_maximal volume hf
    (fun x r hr => euclidean_ball_finite_pos x hr) hq ha x
  rw [polynomial_kernel_mass_scaling ha q x] at h
  calc
    _ = ENNReal.ofReal (a ^ n) *
        ∫⁻ y, f y * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      ac_rfl
    _ ≤ ENNReal.ofReal (a ^ n) *
        (ballMaximal volume f x * (ENNReal.ofReal ((a ^ n)⁻¹) * polynomialKernelMass n q)) :=
      mul_le_mul_right h _
    _ = _ := by
      have h0 : ENNReal.ofReal (a ^ n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ha n)
      rw [ENNReal.ofReal_inv_of_pos (pow_pos ha n)]
      calc
        _ = (ENNReal.ofReal (a ^ n) * (ENNReal.ofReal (a ^ n))⁻¹) *
            (polynomialKernelMass n q * ballMaximal volume f x) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_kernel_convolution_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 < q)
    {K : Space n → H} {f : Space n → ℂ} (hf : Measurable f)
    (hK : ∀ z, ‖K z‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖z‖ + 1) ^ (-q)))) (x : Space n) :
    ‖∫ y, f y • K (x - y)‖ₑ ≤
      ENNReal.ofReal C * (polynomialKernelMass n q *
        ballMaximal volume (fun y => ‖f y‖ₑ) x) := by
  calc
    _ ≤ ∫⁻ y, ‖f y • K (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ‖f y‖ₑ * ‖K (x - y)‖ₑ := by
      apply lintegral_congr
      intro y
      exact enorm_smul _ _
    _ ≤ ∫⁻ y, ENNReal.ofReal C * (‖f y‖ₑ *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) := by
      apply lintegral_mono
      intro y
      calc
        _ ≤ ‖f y‖ₑ * (ENNReal.ofReal C *
            (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖x - y‖ + 1) ^ (-q)))) :=
          mul_le_mul_right (hK (x - y)) _
        _ = _ := by rw [norm_sub_rev x y, ← dist_eq_norm]; ac_rfl
    _ = ENNReal.ofReal C * (∫⁻ y, ‖f y‖ₑ *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * dist y x + 1) ^ (-q)))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (normalized_polynomial_kernel_le_maximal ha hq hf.enorm x) _

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0065

noncomputable section WrapFile0079
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_decay_nearby {E : Type*} [NormedAddCommGroup E]
    {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) {u v : E}
    (huv : a * dist u v ≤ 1) :
    (a * ‖u‖ + 1) ^ (-q) ≤ (2 : ℝ) ^ q * (a * ‖v‖ + 1) ^ (-q) := by
  have htri : ‖v‖ ≤ ‖u‖ + dist u v := by
    simpa only [dist_eq_norm, norm_sub_rev u v] using norm_le_insert' v u
  have hb : (a * ‖v‖ + 1) / 2 ≤ a * ‖u‖ + 1 := by
    have h := mul_le_mul_of_nonneg_left htri ha
    nlinarith [norm_nonneg u, mul_nonneg ha (norm_nonneg u)]
  calc
    _ ≤ ((a * ‖v‖ + 1) / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hq)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num) (-q),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kernel_variation_of_deriv {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hC : 0 ≤ C)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    {x c z : Space n} (hx : a * dist x z ≤ 1) (hc : a * dist c z ≤ 1) :
    ‖K x - K c‖ ≤ (C * 2 ^ q * a * dist x c) *
      (a ^ n * (a * ‖z‖ + 1) ^ (-q)) := by
  have hxb : x ∈ closedBall z (1 / a) := (mem_closedBall).2 ((le_div_iff₀ ha).2 (by nlinarith [hx]))
  have hcb : c ∈ closedBall z (1 / a) := (mem_closedBall).2 ((le_div_iff₀ ha).2 (by nlinarith [hc]))
  have hb (u : Space n) (hu : u ∈ closedBall z (1 / a)) :
      ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (2 ^ q * (a * ‖z‖ + 1) ^ (-q)) := by
    apply (hK u).trans
    apply mul_le_mul_of_nonneg_left
    · apply polynomial_decay_nearby hq ha.le
      have hu' := (le_div_iff₀ ha).1 (mem_closedBall.mp hu)
      nlinarith
    · positivity
  have h := (convex_closedBall z (1 / a)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hKd u) hb hcb hxb
  calc
    _ ≤ (C * (a ^ n * a) * (2 ^ q * (a * ‖z‖ + 1) ^ (-q))) * ‖x - c‖ := h
    _ = _ := by rw [dist_eq_norm]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolution_variation_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a q C : ℝ} (ha : 0 < a) (hq : 0 < q) (hC : 0 ≤ C)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f) {x c z : Space n}
    (hx : a * dist x z ≤ 1) (hc : a * dist c z ≤ 1)
    (hix : Integrable (fun y => f y • K (x - y)))
    (hic : Integrable (fun y => f y • K (c - y))) :
    ‖(∫ y, f y • K (x - y)) - ∫ y, f y • K (c - y)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * a * dist x c) *
        (polynomialKernelMass n q * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let D : Space n → H := fun w => K (w + (x - z)) - K (w + (c - z))
  have hD (w : Space n) : ‖D w‖ₑ ≤ ENNReal.ofReal (C * 2 ^ q * a * dist x c) *
      (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖w‖ + 1) ^ (-q))) := by
    have h := kernel_variation_of_deriv ha hq.le hC hKd hK
      (x := w + (x - z)) (c := w + (c - z)) (z := w)
      (by simpa only [dist_eq_norm, add_sub_cancel_left] using hx)
      (by simpa only [dist_eq_norm, add_sub_cancel_left] using hc)
    have hd : dist (w + (x - z)) (w + (c - z)) = dist x c := by
      simp only [dist_eq_norm]
      congr 1
      abel
    rw [hd] at h
    simpa only [D, ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ C * 2 ^ q * a * dist x c),
      ENNReal.ofReal_mul (pow_nonneg ha.le n)] using ENNReal.ofReal_le_ofReal h
  have h := enorm_kernel_convolution_le_maximal ha hq hf hD z
  rw [← integral_sub hix hic]
  convert h using 1
  apply congrArg enorm
  apply integral_congr_ae
  filter_upwards [] with y
  dsimp [D]
  rw [smul_sub]
  congr 2 <;> abel_nf

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0079

noncomputable section WrapFile0080
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_decay_tail {a R q r t : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hqr : r ≤ q) (ht : R ≤ t) :
    (a * t + 1) ^ (-q) ≤ (a * R) ^ (r - q) * (a * t + 1) ^ (-r) := by
  have ht0 : 0 < t := hR.trans_le ht
  have hb : 0 < a * t + 1 := by positivity
  have hpow : (a * t + 1) ^ (r - q) ≤ (a * R) ^ (r - q) := by
    apply Real.rpow_le_rpow_of_nonpos (mul_pos ha hR) _ (sub_nonpos.mpr hqr)
    nlinarith
  calc
    _ = (a * t + 1) ^ (r - q) * (a * t + 1) ^ (-r) := by
      rw [← Real.rpow_add hb]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hb.le _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_decay_of_half_shift {E : Type*} [NormedAddCommGroup E]
    {a q R : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    {w v : E} (hw : R ≤ ‖w‖) (hv : ‖v‖ ≤ R / 2) :
    (a * ‖w + v‖ + 1) ^ (-q) ≤ 2 ^ q * (a * ‖w‖ + 1) ^ (-q) := by
  have htri : ‖w‖ ≤ ‖w + v‖ + ‖v‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (w + v) v
  have hrel : ‖w‖ ≤ 2 * ‖w + v‖ := by linarith
  have hb : (a * ‖w‖ + 1) / 2 ≤ a * ‖w + v‖ + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hrel ha]
  calc
    _ ≤ ((a * ‖w‖ + 1) / 2) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr hq)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num) (-q),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_truncated_shifted_kernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a R q r C : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hq : 0 ≤ q) (hqr : r ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {v : Space n} (hv : ‖v‖ ≤ R / 2) (w : Space n) :
    ‖(if R ≤ ‖w‖ then K (w + v) else 0)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * R) ^ (r - q)) *
        (ENNReal.ofReal (a ^ n) * ENNReal.ofReal ((a * ‖w‖ + 1) ^ (-r))) := by
  split_ifs with hw
  · have h : ‖K (w + v)‖ ≤ (C * 2 ^ q * (a * R) ^ (r - q)) *
        (a ^ n * (a * ‖w‖ + 1) ^ (-r)) := by
      calc
        _ ≤ C * a ^ n * (2 ^ q * (a * ‖w‖ + 1) ^ (-q)) :=
          (hK _).trans (mul_le_mul_of_nonneg_left
            (polynomial_decay_of_half_shift ha.le hq hw hv) (by positivity))
        _ ≤ C * a ^ n * (2 ^ q * ((a * R) ^ (r - q) * (a * ‖w‖ + 1) ^ (-r))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (polynomial_decay_tail ha hR hqr hw) (by positivity)
        _ = _ := by ring
    simpa only [ofReal_norm, ENNReal.ofReal_mul
      (by positivity : 0 ≤ C * 2 ^ q * (a * R) ^ (r - q)),
      ENNReal.ofReal_mul (pow_nonneg ha.le n)] using ENNReal.ofReal_le_ofReal h
  · simp only [enorm_zero]
    exact bot_le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tail_convolution_le_maximal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {a R q r C : ℝ} (ha : 0 < a) (hR : 0 < R) (hr : 0 < r)
    (hqr : r ≤ q) (hC : 0 ≤ C) {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f) {x z : Space n}
    (hx : dist x z ≤ R / 2)
    (hfzero : ∀ y, dist y z < R → f y = 0) :
    ‖∫ y, f y • K (x - y)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * R) ^ (r - q)) *
        (polynomialKernelMass n r * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let D : Space n → H := fun w => if R ≤ ‖w‖ then K (w + (x - z)) else 0
  have hD := enorm_truncated_shifted_kernel ha hR (hr.le.trans hqr) hqr hC hK
    (v := x - z) (by simpa only [dist_eq_norm] using hx)
  have h := enorm_kernel_convolution_le_maximal ha hr hf hD z
  convert h using 1
  apply congrArg enorm
  apply integral_congr_ae
  filter_upwards [] with y
  split_ifs with hy
  · congr 2
    abel
  · have hf0 := hfzero y (by simpa only [dist_eq_norm, norm_sub_rev y z] using lt_of_not_ge hy)
    simp only [hf0, zero_smul, smul_zero]

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0080

noncomputable section WrapFile0081
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal Convolution

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) : H :=
  ∫ y, f y • K (x - y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f) (hK : Integrable K) :
    Integrable (convolveKernel K f) :=
  hf.integrable_convolution (L := ContinuousLinearMap.lsmul ℂ ℂ) hK

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_convolveKernel {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖)) :
    Continuous (convolveKernel K f) :=
  hB.continuous_convolution_right_of_integrable (L := ContinuousLinearMap.lsmul ℂ ℂ) hf hK

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_convolveKernel_integrand {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖)) (x : Space n) :
    Integrable (fun y => f y • K (x - y)) := by
  have hb : BddAbove ((fun i => ‖K i‖) '' ((fun t => x - t) ⁻¹' univ)) := by
    simpa only [preimage_univ, image_univ] using hB
  exact hb.convolutionExistsAt (L := ContinuousLinearMap.lsmul ℂ ℂ) MeasurableSet.univ
    (subset_univ _) hf.integrableOn hK.aestronglyMeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) {B : ℝ} (hB : ∀ x, ‖K x‖ ≤ B) (x : Space n) :
    ‖convolveKernel K f x‖ ≤ (∫ y, ‖f y‖) * B := by
  have hbi : BddAbove (range fun x => ‖K x‖) := ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
  calc
    _ ≤ ∫ y, ‖f y • K (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f y‖ * B := by
      apply integral_mono (integrable_convolveKernel_integrand hf hK hbi x).norm (hf.norm.mul_const B)
      intro y
      dsimp only
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_of_polynomial_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a q C : ℝ} (ha : 0 < a) (hq : (n : ℝ) < q)
    {K : Space n → H} (hKm : AEStronglyMeasurable K)
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q)) :
    Integrable K := by
  refine ⟨hKm, ?_⟩
  change (∫⁻ u, ‖K u‖ₑ) < ∞
  have hmass : (∫⁻ u : Space n, ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q))) < ∞ := by
    have h := polynomial_kernel_mass_scaling ha q (0 : Space n)
    simp only [dist_zero_right] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (polynomialKernelMass_lt_top hq)
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (C * a ^ n) * ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q)) := by
      apply lintegral_mono
      intro u
      have h := ENNReal.ofReal_le_ofReal (hK u)
      rw [ofReal_norm, ENNReal.ofReal_mul' (Real.rpow_nonneg (by positivity) _)] at h
      exact h
    _ = ENNReal.ofReal (C * a ^ n) * ∫⁻ u : Space n, ENNReal.ofReal ((a * ‖u‖ + 1) ^ (-q)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bounded_of_polynomial_decay {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] {a q C : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q)) :
    ∀ u, ‖K u‖ ≤ C * a ^ n := by
  intro u
  calc
    _ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q) := hK u
    _ ≤ C * a ^ n * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_nonneg ha (norm_nonneg u)])
        (neg_nonpos.mpr hq)) (mul_nonneg hC (pow_nonneg ha _))
    _ = _ := mul_one _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolveKernel_indicator_add_compl {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hf : Integrable f)
    (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖))
    {P : Set (Space n)} (hP : MeasurableSet P) (x : Space n) :
    convolveKernel K f x = convolveKernel K (P.indicator f) x +
      convolveKernel K (Pᶜ.indicator f) x := by
  rw [convolveKernel, convolveKernel, convolveKernel, ← integral_add
    (integrable_convolveKernel_integrand (hf.indicator hP) hK hB x)
    (integrable_convolveKernel_integrand (hf.indicator hP.compl) hK hB x)]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ P <;> simp [hy]

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0081

noncomputable section WrapFile0119
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolveKernel_commuted {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Space n → H) (f : Space n → ℂ) (x : Space n) :
    convolveKernel K f x = ∫ y, f (x - y) • K y := by
  unfold convolveKernel
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => f y • K (x - y)) volume x).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_convolveKernel_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} {f : Space n → ℂ} (hK : Continuous K)
    (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (convolveKernel K f) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hconv : AEStronglyMeasurable (convolveKernel K f) volume :=
    hf.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      hK.aestronglyMeasurable
  have he : (∫⁻ x, ‖convolveKernel K f x‖ₑ ^ p.toReal) ≤
      (∫⁻ y, ‖K y‖ₑ) ^ p.toReal * ∫⁻ x, ‖f x‖ₑ ^ p.toReal := by
    apply le_trans ?_ (OAI.Analysis.Fourier.WavePackets.lintegral_convolution_rpow_le
      hK.enorm.measurable hf.enorm hpr)
    apply lintegral_mono
    intro x
    apply ENNReal.rpow_le_rpow ?_ hpr0.le
    rw [convolveKernel_commuted]
    simpa only [enorm_smul, mul_comm] using
      enorm_integral_le_lintegral_enorm (fun y => f (x - y) • K y)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hconv,
    eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable]
  have hb := ENNReal.rpow_le_rpow he (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one] using hb

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0119

noncomputable section WrapFile0120
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal NNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_schwartz_eLpNorm_sub_le {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ} (hf : MemLp f p volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hc, hd, hbound⟩ := MemLp.exist_eLpNorm_sub_le hpt hp hf hε
  exact ⟨hc.toSchwartzMap hd, hbound⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_pos_mul_ofReal_le {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ C * ENNReal.ofReal η ≤ ε := by
  have he : 0 < (ε : ℝ) := hε
  refine ⟨(ε : ℝ) / (C.toReal + 1), by positivity, ?_⟩
  have hb : C.toReal * ((ε : ℝ) / (C.toReal + 1)) ≤ ε := by
    calc
      _ ≤ (C.toReal + 1) * ((ε : ℝ) / (C.toReal + 1)) := by
        gcongr
        linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    using ENNReal.ofReal_le_ofReal hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolveKernel_add {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hB : BddAbove (range fun x => ‖K x‖))
    {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) :
    convolveKernel K (f + g) = fun x => convolveKernel K f x + convolveKernel K g x := by
  funext x
  unfold convolveKernel
  simp only [Pi.add_apply, add_smul]
  exact integral_add (integrable_convolveKernel_integrand hf hK hB x)
    (integrable_convolveKernel_integrand hg hK hB x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolution_bound_of_schwartz {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hKi : Integrable K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let B := eLpNorm K 1 volume
  have hB : B ≠ ⊤ := (memLp_one_iff_integrable.mpr hKi).ne
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η, hη, herror⟩ := exists_pos_mul_ofReal_le (C := A + B)
    (ENNReal.add_ne_top.2 ⟨hA, hB⟩) hε
  obtain ⟨g, hg⟩ := exists_schwartz_eLpNorm_sub_le hp hpt hfp hη
  have hgm : Measurable (g : Space n → ℂ) := g.continuous.measurable
  have hnormg : eLpNorm g p volume ≤ eLpNorm f p volume + ENNReal.ofReal η := by
    have hid : (g : Space n → ℂ) = f - (f - (g : Space n → ℂ)) := by ext x; simp
    calc
      _ = eLpNorm (f - (f - (g : Space n → ℂ))) p volume := congrArg (fun u => eLpNorm u p volume) hid
      _ ≤ eLpNorm f p volume + eLpNorm (f - (g : Space n → ℂ)) p volume := eLpNorm_sub_le hp
      _ ≤ _ := add_le_add le_rfl hg
  have hsum : convolveKernel K f =
      fun x => convolveKernel K g x + convolveKernel K (f - (g : Space n → ℂ)) x := by
    have hid : f = (g : Space n → ℂ) + (f - (g : Space n → ℂ)) := by ext x; simp
    exact (congrArg (convolveKernel K) hid).trans
      (convolveKernel_add hK hKb g.integrable (hfi.sub g.integrable))
  calc
    _ = eLpNorm (fun x => convolveKernel K g x + convolveKernel K (f - (g : Space n → ℂ)) x) p volume :=
      congrArg (fun u => eLpNorm u p volume) hsum
    _ ≤ eLpNorm (convolveKernel K g) p volume +
        eLpNorm (convolveKernel K (f - (g : Space n → ℂ))) p volume := eLpNorm_add_le hp
    _ ≤ A * eLpNorm g p volume + B * eLpNorm (f - (g : Space n → ℂ)) p volume := add_le_add (hbound g) (eLpNorm_convolveKernel_le hK (hfm.sub hgm) hp hpt)
    _ ≤ A * (eLpNorm f p volume + ENNReal.ofReal η) + B * ENNReal.ofReal η := by
      gcongr
    _ = A * eLpNorm f p volume + (A + B) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl herror

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolution_bound_of_schwartz_ae {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {K : Space n → H} (hK : Continuous K) (hKi : Integrable K)
    (hKb : BddAbove (range fun x => ‖K x‖)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (convolveKernel K g) p volume ≤ A * eLpNorm g p volume)
    {f : Space n → ℂ} (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (convolveKernel K f) p volume ≤ A * eLpNorm f p volume := by
  let g := hfi.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := hfi.aestronglyMeasurable.ae_eq_mk
  have hcg : convolveKernel K f = convolveKernel K g := by
    funext x
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  rw [hcg, eLpNorm_congr_ae hfg]
  have hgp : MemLp g p volume := by
    change eLpNorm g p volume < ⊤
    rw [← eLpNorm_congr_ae hfg]
    exact hfp
  exact convolution_bound_of_schwartz hK hKi hKb hp hpt hA hbound
    hfi.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hfi.congr hfg) hgp

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0120

noncomputable section WrapFile0537
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bound_of_schwartz_dense {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (T : (Space n → ℂ) → Y → ℂ)
    (hadd : ∀ g h, Integrable g → Integrable h → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (T g) p ν ≤ A * eLpNorm g p volume)
    (hrough : ∀ g, Measurable g → Integrable g → MemLp g p volume →
      eLpNorm (T g) p ν ≤ B * eLpNorm g p volume)
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f) (hfp : MemLp f p volume) :
    eLpNorm (T f) p ν ≤ A * eLpNorm f p volume := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η,hη,herror⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := A + B) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) hε
  obtain ⟨g,hg⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hp hpt hfp hη
  have hnormg : eLpNorm g p volume ≤ eLpNorm f p volume + ENNReal.ofReal η := by
    have hid : (g : Space n → ℂ) = f - (f - (g : Space n → ℂ)) := by ext x; simp
    rw [hid]
    exact (eLpNorm_sub_le hp).trans (add_le_add le_rfl hg)
  have hid : (fun x => g x + (f - (g : Space n → ℂ)) x) = f := by ext x; simp
  have hsum : T f = fun y => T g y + T (f - (g : Space n → ℂ)) y := by
    funext y
    simpa only [hid] using hadd g (f - (g : Space n → ℂ)) g.integrable (hfi.sub g.integrable) y
  rw [hsum]
  calc
    _ ≤ eLpNorm (T g) p ν + eLpNorm (T (f - (g : Space n → ℂ))) p ν := eLpNorm_add_le hp
    _ ≤ A * eLpNorm g p volume + B * eLpNorm (f - (g : Space n → ℂ)) p volume := add_le_add (hsharp g) (hrough _ (hfm.sub g.continuous.measurable)
        (hfi.sub g.integrable) (hfp.sub (g.memLp p volume)))
    _ ≤ A * (eLpNorm f p volume + ENNReal.ofReal η) + B * ENNReal.ofReal η := by gcongr
    _ = A * eLpNorm f p volume + (A + B) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl herror

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0537

noncomputable section WrapFile0084
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_rpow_le_rpow_sum {I : Type*} (s : Finset I) (a : I → ℝ≥0∞)
    {q : ℝ} (hq : 1 ≤ q) : ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_middle_holder {I : Type*} (s : Finset I) (a : I → ℝ≥0∞)
    {p : ℝ} (hp : 2 ≤ p) :
    (∑ i ∈ s, a i) ^ (1 / 2 : ℝ) ≤
      (s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) * (∑ i ∈ s, a i ^ (p / 2)) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have h := ENNReal.rpow_le_rpow
    (ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s) (f := a) (by linarith : 1 ≤ p / 2)) hq
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ← ENNReal.rpow_mul] at h
  have h1 : p / 2 * (1 / p) = (1 / 2 : ℝ) := by field_simp
  have h2 : (p / 2 - 1) * (1 / p) = 1 / 2 - 1 / p := by field_simp
  simpa only [h1, h2] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximal_squares_sum_moment {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have he (i : I) (hi : i ∈ s) (x : Space n) :
      ENNReal.ofReal ((b i x) ^ 2) ^ (p / 2) = ENNReal.ofReal (b i x) ^ p := by
    rw [ENNReal.ofReal_pow (hbn i hi x), ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul]
    congr 1
    ring
  calc
    _ = ∑ i ∈ s, ∫⁻ x,
        ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2) :=
      lintegral_finsetSum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)
    _ ≤ ∑ i ∈ s, ((2 : ℝ≥0∞) ^ (p / 2) *
        ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, ENNReal.ofReal (b i x) ^ p := by
      apply Finset.sum_le_sum
      intro i hi
      have h := ballMaximal_strong_moment volume ((hb i hi).pow_const 2)
        (fun x => sq_nonneg (b i x)) (by linarith : 1 < p / 2)
        (D := (5 : ℝ) ^ n) (by positivity)
        (fun x r hr => euclidean_ball_finite_pos x hr)
        (fun x r hr => (euclidean_ball_five x r).le)
      simpa only [he i hi] using h
    _ = ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (b i x) ^ p := by
      rw [lintegral_finsetSum s (fun i hi => (hb i hi).ennreal_ofReal.pow_const p), Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro x
      have h := sum_rpow_le_rpow_sum s (fun i => ENNReal.ofReal (b i x) ^ (2 : ℝ))
        (by linarith : 1 ≤ p / 2)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_maximal_squares_envelope_le {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    eLpNorm (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p))
      (ENNReal.ofReal p) volume ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) *
        eLpNorm (fun x => (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hm : Measurable (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hw : Measurable (fun x => (∑ i ∈ s, ENNReal.ofReal (b i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum s (fun i hi => (hb i hi).ennreal_ofReal.pow_const _)).pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hw.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel (ne_of_gt hp0), ENNReal.rpow_one,
    show (1 / 2 : ℝ) * p = p / 2 by ring]
  have h := ENNReal.rpow_le_rpow (maximal_squares_sum_moment s b hb hbn hp)
    (one_div_pos.mpr hp0).le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximal_squares_sum_moment_raw {n : ℕ} {I : Type*} (s : Finset I)
    (b : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) {p : ℝ} (hp : 2 < p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      ((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) *
        ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (b i x) ^ p := by
  rw [lintegral_finsetSum s (fun i hi => (measurable_ballMaximal volume _).pow_const _),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := ballMaximal_strong_moment volume ((hb i hi).pow_const 2)
    (fun x => sq_nonneg (b i x)) (by linarith : 1 < p / 2)
    (D := (5 : ℝ) ^ n) (by positivity)
    (fun x r hr => euclidean_ball_finite_pos x hr)
    (fun x r hr => (euclidean_ball_five x r).le)
  have he (x : Space n) : ENNReal.ofReal ((b i x) ^ 2) ^ (p / 2) =
      ENNReal.ofReal (b i x) ^ p := by
    rw [ENNReal.ofReal_pow (hbn i hi x), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    congr 1
    ring
  simpa only [he] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximal_squares_sum_moment_of_scalar_bounds {n : ℕ} {I : Type*} (s : Finset I)
    (b f : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) (hf : ∀ i ∈ s, Measurable (f i))
    {p : ℝ} (hp : 2 < p) {B : ℝ≥0∞}
    (hbp : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (b i x) ^ p) ≤
      B * ∫⁻ x, ENNReal.ofReal (f i x) ^ p) :
    (∫⁻ x, ∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ≤
      (((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) * B) *
        ∫⁻ x, (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (p / 2) := by
  have h := maximal_squares_sum_moment_raw s b hb hbn hp
  refine h.trans ?_
  conv_rhs => rw [mul_assoc]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ i ∈ s, B * ∫⁻ x, ENNReal.ofReal (f i x) ^ p := Finset.sum_le_sum hbp
    _ = B * ∫⁻ x, ∑ i ∈ s, ENNReal.ofReal (f i x) ^ p := by
      rw [lintegral_finsetSum s (fun i hi => (hf i hi).ennreal_ofReal.pow_const p), Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro x
      have h := sum_rpow_le_rpow_sum s (fun i => ENNReal.ofReal (f i x) ^ (2 : ℝ))
        (by linarith : 1 ≤ p / 2)
      simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_rpow_eq_moment {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) {f : X → E} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moment_le_of_eLpNorm_le {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure X) {f : X → E} {g : X → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ B * eLpNorm g (ENNReal.ofReal p) μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤ B ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  have hh := ENNReal.rpow_le_rpow h hp.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    eLpNorm_rpow_eq_moment μ hf hp, eLpNorm_rpow_eq_moment μ hg hp] at hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_middle_envelope_le {n : ℕ} {I : Type*} (s : Finset I)
    (b f : I → Space n → ℝ) (hb : ∀ i ∈ s, Measurable (b i))
    (hbn : ∀ i ∈ s, ∀ x, 0 ≤ b i x) (hf : ∀ i ∈ s, Measurable (f i))
    (hfn : ∀ i ∈ s, ∀ x, 0 ≤ f i x) {p : ℝ} (hp : 2 < p) {B : ℝ≥0∞}
    (hbp : ∀ i ∈ s, eLpNorm (b i) (ENNReal.ofReal p) volume ≤
      B * eLpNorm (f i) (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p))
      (ENNReal.ofReal p) volume ≤
      ((((2 : ℝ≥0∞) ^ (p / 2) * ENNReal.ofReal ((5 : ℝ) ^ n * (p / 2) / (p / 2 - 1))) ^ (1 / p)) * B) *
        eLpNorm (fun x => (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hm : Measurable (fun x => (∑ i ∈ s,
      ballMaximal volume (fun y => ENNReal.ofReal ((b i y) ^ 2)) x ^ (p / 2)) ^ (1 / p)) :=
    (Finset.measurable_sum s (fun i hi => (measurable_ballMaximal volume _).pow_const _)).pow_const _
  have hw : Measurable (fun x => (∑ i ∈ s, ENNReal.ofReal (f i x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
    (Finset.measurable_sum s (fun i hi => (hf i hi).ennreal_ofReal.pow_const _)).pow_const _
  have hbound : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (b i x) ^ p) ≤
      B ^ p * ∫⁻ x, ENNReal.ofReal (f i x) ^ p := by
    intro i hi
    simpa only [Real.enorm_eq_ofReal (hbn i hi _), Real.enorm_eq_ofReal (hfn i hi _)] using
      moment_le_of_eLpNorm_le volume (hb i hi).aestronglyMeasurable
        (hf i hi).aestronglyMeasurable hp0 (hbp i hi)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hw.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hp0.le, enorm_eq_self, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    show (1 / 2 : ℝ) * p = p / 2 by ring]
  have h := ENNReal.rpow_le_rpow
    (maximal_squares_sum_moment_of_scalar_bounds s b f hb hbn hf hp hbound) hp1
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.mul_rpow_of_nonneg _ _ hp1,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h
  exact h

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0084

noncomputable section WrapFile0085
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laverage_le_square_root {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f)
    (hμ0 : μ Set.univ ≠ 0) (hμtop : μ Set.univ ≠ ∞) :
    (⨍⁻ x, f x ∂μ) ≤ (⨍⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  let ν : Measure X := (μ Set.univ)⁻¹ • μ
  have hν : ν Set.univ = 1 := by
    simp only [ν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ0 hμtop]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (show (2 : ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := f) (g := fun _ => 1) hf.aemeasurable measurable_const.aemeasurable
  simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, hν,
    laverage, ν] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem set_average_le_square_root {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) (Q : Set X)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) :
    (∫⁻ x in Q, f x ∂μ) / μ Q ≤
      ((∫⁻ x in Q, f x ^ (2 : ℝ) ∂μ) / μ Q) ^ (1 / 2 : ℝ) := by
  rw [← setLAverage_eq, ← setLAverage_eq]
  exact laverage_le_square_root (μ.restrict Q) f hf (by simpa) (by simpa)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def vectorNorm {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : ℝ := ‖(WithLp.toLp 2 v : PiLp 2 (fun _ : I => H))‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_eq_sqrt {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v = Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  exact PiLp.norm_eq_of_L2 _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_nonneg {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : 0 ≤ vectorNorm v := norm_nonneg _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_sq {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : I => H) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_vectorNorm_sub_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v w : I → H) : |vectorNorm v - vectorNorm w| ≤ vectorNorm (fun i => v i - w i) := by
  exact abs_norm_sub_norm_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_add_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v w : I → H) : vectorNorm (fun i => v i + w i) ≤ vectorNorm v + vectorNorm w := by
  exact norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_le_weighted {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) (a : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, ‖v i‖ ≤ a i * c) :
    vectorNorm v ≤ Real.sqrt (∑ i, a i ^ 2) * c := by
  rw [vectorNorm_eq_sqrt]
  calc
    _ ≤ Real.sqrt (∑ i, (a i * c) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (ha i) hc)).mpr (hv i))
    _ = Real.sqrt ((∑ i, a i ^ 2) * c ^ 2) := by
      congr 1
      simp only [mul_pow, Finset.sum_mul]
    _ = _ := by
      rw [Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))), Real.sqrt_sq hc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_le_sum_norm {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (v : I → H) : vectorNorm v ≤ ∑ i, ‖v i‖ := by
  rw [vectorNorm_eq_sqrt]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => norm_nonneg (v i)))).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg (fun i _ => norm_nonneg (v i))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_vectorNorm {X I H : Type*} [TopologicalSpace X] [Fintype I]
    [SeminormedAddCommGroup H] (v : I → X → H) (hv : ∀ i, Continuous (v i)) :
    Continuous (fun x => vectorNorm (fun i => v i x)) := by
  simp only [vectorNorm_eq_sqrt]
  exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ (fun i _ => (hv i).norm.pow 2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_vectorNorm {X I H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype I] [NormedAddCommGroup H]
    (μ : Measure X) (v : I → X → H) (hvc : ∀ i, Continuous (v i)) (hv : ∀ i, Integrable (v i) μ) :
    Integrable (fun x => vectorNorm (fun i => v i x)) μ := by
  apply (integrable_finsetSum Finset.univ (fun i _ => (hv i).norm)).mono'
    (continuous_vectorNorm v hvc).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (vectorNorm_nonneg _)]
  exact vectorNorm_le_sum_norm _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_mono {I H G : Type*} [Fintype I]
    [SeminormedAddCommGroup H] [SeminormedAddCommGroup G]
    (v : I → H) (w : I → G) (h : ∀ i, ‖v i‖ ≤ ‖w i‖) :
    vectorNorm v ≤ vectorNorm w := by
  rw [vectorNorm_eq_sqrt, vectorNorm_eq_sqrt]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem component_norm_le_vectorNorm {I H : Type*} [Fintype I]
    [SeminormedAddCommGroup H] (v : I → H) (i : I) : ‖v i‖ ≤ vectorNorm v :=
  PiLp.norm_apply_le (WithLp.toLp 2 v) i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorNorm_four_add_le {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (a b c d : I → H) :
    vectorNorm (fun i => a i + b i + c i + d i) ≤
      vectorNorm a + vectorNorm b + vectorNorm c + vectorNorm d := by
  have hab := vectorNorm_add_le a b
  have habc := vectorNorm_add_le (fun i => a i + b i) c
  have habcd := vectorNorm_add_le (fun i => a i + b i + c i) d
  exact habcd.trans (add_le_add (habc.trans (add_le_add hab le_rfl)) le_rfl)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0085

noncomputable section WrapFile0086
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory BoxIntegral Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cubeCorner {n : ℕ} (Q : Box (Fin n)) : Space n := WithLp.toLp 2 Q.upper

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dist_cubeCorner_le {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (_ : 0 ≤ s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {x : Space n} (hx : x ∈ euclideanBox Q) :
    dist x (cubeCorner Q) ≤ (n : ℝ) * s := by
  have hd (i : Fin n) : ‖x i - Q.upper i‖ ≤ s := by
    have hi := hx i
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hi.2)]
    linarith [hi.1, hside i]
  calc
    _ = vectorNorm (fun i => x i - Q.upper i) := by rfl
    _ ≤ ∑ i, ‖x i - Q.upper i‖ := vectorNorm_le_sum_norm _
    _ ≤ ∑ _i : Fin n, s := Finset.sum_le_sum (fun i _ => hd i)
    _ = _ := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclideanBox_subset_ball {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s) :
    euclideanBox Q ⊆ ball (cubeCorner Q) (((n : ℝ) + 1) * s) := by
  intro x hx
  rw [Metric.mem_ball]
  exact (dist_cubeCorner_le Q hs.le hside hx).trans_lt (by nlinarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dist_le_cube_diameter {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 ≤ s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    dist x z ≤ 2 * (n : ℝ) * s := by
  calc
    _ ≤ dist x (cubeCorner Q) + dist (cubeCorner Q) z := dist_triangle _ _ _
    _ = dist x (cubeCorner Q) + dist z (cubeCorner Q) := by rw [dist_comm (cubeCorner Q)]
    _ ≤ (n : ℝ) * s + (n : ℝ) * s := add_le_add (dist_cubeCorner_le Q hs hside hx) (dist_cubeCorner_le Q hs hside hz)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_euclideanCube {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hside : ∀ i, Q.upper i - Q.lower i = s) :
    volume (euclideanBox Q) = ENNReal.ofReal s ^ n := by
  rw [volume_euclideanBox, Box.coe_eq_pi, Real.volume_pi_Ioc]
  simp only [hside, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_enlarged_cube_ball {n : ℕ} (Q : Box (Fin n)) {s a : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hside : ∀ i, Q.upper i - Q.lower i = s) :
    volume (ball (cubeCorner Q) (a * s)) =
      (ENNReal.ofReal (a ^ n) * volume (ball (0 : Space n) 1)) * volume (euclideanBox Q) := by
  rw [show a * s = (a * s) * 1 by ring,
    Measure.addHaar_ball_mul_of_pos volume (cubeCorner Q) (mul_pos ha hs) 1,
    volume_euclideanCube Q hside]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, mul_pow]
  rw [ENNReal.ofReal_mul (pow_nonneg ha.le _), ENNReal.ofReal_pow hs.le]
  ac_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complement_enlarged_ball_vanishes {n : ℕ} (Q : Box (Fin n)) {s : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    {z : Space n} (hz : z ∈ euclideanBox Q) (f : Space n → ℂ)
    {y : Space n} (hy : dist y z < 4 * (((n : ℝ) + 1) * s)) :
    (ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))ᶜ.indicator f y = 0 := by
  have hzball := euclideanBox_subset_ball Q hs hside hz
  have hr : 0 < ((n : ℝ) + 1) * s := by positivity
  have hyball : y ∈ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)) := by
    rw [Metric.mem_ball]
    calc
      dist y (cubeCorner Q) ≤ dist y z + dist z (cubeCorner Q) := dist_triangle _ _ _
      _ < 4 * (((n : ℝ) + 1) * s) + (((n : ℝ) + 1) * s) := add_lt_add hy hzball
      _ < _ := by linarith
  exact Set.indicator_of_notMem (by simpa using hyball) f

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0086

noncomputable section WrapFile0090
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_vectorNorm_sq {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    (v : I → H) :
    ENNReal.ofReal (vectorNorm v) ^ (2 : ℝ) = ∑ i, ‖v i‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (vectorNorm_nonneg v), vectorNorm_sq,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖v i‖)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_vectorNorm {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (v : I → X → H) (hv : ∀ i, Measurable (v i)) :
    Measurable (fun x => vectorNorm (fun i => v i x)) := by
  simp only [vectorNorm_eq_sqrt]
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum Finset.univ (fun i _ => (hv i).norm.pow_const 2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localized_vector_L2_moment {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure X) (u : I → X → H) (f : I → X → ℂ)
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hf : ∀ i, Measurable (f i))
    {P : Set X} (hP : MeasurableSet P) {B : ℝ≥0∞}
    (h2 : ∀ i, eLpNorm (u i) 2 μ ≤ B * eLpNorm (P.indicator (f i)) 2 μ) :
    (∫⁻ x, ∑ i, ‖u i x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      B ^ (2 : ℝ) * ∫⁻ x in P, ∑ i, ‖f i x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [lintegral_finsetSum' Finset.univ (fun i _ => (hu i).enorm.pow_const 2),
    lintegral_finsetSum Finset.univ (fun i _ => (hf i).enorm.pow_const 2), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := moment_le_of_eLpNorm_le μ (hu i) ((hf i).indicator hP).aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 2) (by simpa using h2 i)
  have he : (fun x => ‖P.indicator (f i) x‖ₑ ^ (2 : ℝ)) =
      P.indicator (fun x => ‖f i x‖ₑ ^ (2 : ℝ)) := by
    ext x
    by_cases hx : x ∈ P <;> simp [hx]
  rw [he, lintegral_indicator hP] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localized_vector_average_le_maximal {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i))
    {Q P : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    (hP : MeasurableSet P) {c z : Space n} {R : ℝ}
    (hPball : P ⊆ ball c R) (hz : z ∈ ball c R) {B D : ℝ≥0∞}
    (hvol : volume (ball c R) ≤ D * volume Q)
    (h2 : ∀ i, eLpNorm (u i) 2 volume ≤ B * eLpNorm (P.indicator (f i)) 2 volume) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) / volume Q ≤
      B * (D * ballMaximal volume (fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  let F : Space n → ℝ≥0∞ := fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)
  let M := ballMaximal volume F z
  have hball := euclidean_ball_finite_pos c (nonempty_ball.mp ⟨z, hz⟩)
  have havg : (∫⁻ x in ball c R, F x) ≤ M * volume (ball c R) := by
    apply (ENNReal.div_le_iff_le_mul (.inl hball.1) (.inl hball.2)).mp
    exact le_iSup_of_le (c, R) (le_iSup_of_le hz le_rfl)
  have hmoment : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) ≤
      B ^ (2 : ℝ) * (M * (D * volume Q)) := by
    simp_rw [enorm_vectorNorm_sq]
    calc
      _ ≤ ∫⁻ x, ∑ i, ‖u i x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ B ^ (2 : ℝ) * ∫⁻ x in P, F x :=
        localized_vector_L2_moment volume u f (fun i => (hu i).aestronglyMeasurable) hf hP h2
      _ ≤ B ^ (2 : ℝ) * ∫⁻ x in ball c R, F x :=
        mul_le_mul_right (lintegral_mono' (Measure.restrict_mono_set _ hPball) le_rfl) _
      _ ≤ B ^ (2 : ℝ) * (M * volume (ball c R)) := mul_le_mul_right havg _
      _ ≤ _ := mul_le_mul_right (mul_le_mul_right hvol _) _
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm u hu).ennreal_ofReal Q hQ0 hQtop
    _ ≤ ((B ^ (2 : ℝ) * (M * (D * volume Q))) / volume Q) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.div_le_div_right hmoment _) (by positivity)
    _ = _ := by
      have he : B ^ (2 : ℝ) * (M * (D * volume Q)) =
          (B ^ (2 : ℝ) * (D * M)) * volume Q := by ac_rfl
      rw [he, ENNReal.mul_div_cancel_right hQ0 hQtop,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul]
      norm_num [M, F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cubeBallRatio (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((8 * ((n : ℝ) + 1)) ^ n) * volume (ball (0 : Space n) 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cubeBallRatio_lt_top (n : ℕ) : cubeBallRatio n < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localized_cube_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (Q : BoxIntegral.Box (Fin n)) {s : ℝ} (hs : 0 < s)
    (hside : ∀ i, Q.upper i - Q.lower i = s)
    (u : I → Space n → H) (f : I → Space n → ℂ)
    (hu : ∀ i, Measurable (u i)) (hf : ∀ i, Measurable (f i)) {B : ℝ≥0∞}
    (h2 : ∀ i, eLpNorm (u i) 2 volume ≤ B * eLpNorm
      ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s))).indicator (f i)) 2 volume)
    {z : Space n} (hz : z ∈ euclideanBox Q) :
    (∫⁻ x in euclideanBox Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) /
      volume (euclideanBox Q) ≤
      B * (cubeBallRatio n * ballMaximal volume
        (fun x => ∑ i, ‖f i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) := by
  have hzball : z ∈ ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)) := by
    have hz0 := euclideanBox_subset_ball Q hs hside hz
    have hr : 0 < ((n : ℝ) + 1) * s := by positivity
    exact mem_ball.mpr ((mem_ball.mp hz0).trans_le (by linarith))
  apply localized_vector_average_le_maximal u f hu hf
    (P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))
    (c := cubeCorner Q) (R := 8 * (((n : ℝ) + 1) * s))
    (by rw [volume_euclideanBox]; exact volume_box_ne_zero Q)
    (by rw [volume_euclideanBox]; exact (Q.measure_coe_lt_top volume).ne)
    isOpen_ball.measurableSet (Subset.refl _) hzball
  · exact (by simpa only [cubeBallRatio, mul_assoc] using
      (volume_enlarged_cube_ball Q hs (show 0 < 8 * ((n : ℝ) + 1) by positivity) hside).le)
  · exact h2

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0090

noncomputable section WrapFile0088
namespace OAI.Analysis.Fourier.SquareFunction

open scoped BigOperators

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_geometric_lower {s : Finset ℤ} {b : ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hb : ∀ k ∈ s, k ≤ b) :
    ∑ k ∈ s, t ^ (b - k) ≤ (1 - t)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun k : ℤ => (b - k).toNat) (s : Set ℤ) := by
    intro k hk l hl he
    have hek := Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))
    have hel := Int.toNat_of_nonneg (sub_nonneg.mpr (hb l hl))
    have he' := congrArg (fun m : ℕ => (m : ℤ)) he
    rw [hek, hel] at he'
    omega
  have hs : ∑ k ∈ s, t ^ (b - k) = ∑ m ∈ s.image (fun k => (b - k).toNat), t ^ m := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))]
  rw [hs]
  exact ((summable_geometric_of_lt_one ht0 ht1).sum_le_tsum _
    (fun m _ => pow_nonneg ht0 m)).trans_eq (tsum_geometric_of_lt_one ht0 ht1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_geometric_upper {s : Finset ℤ} {b : ℤ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hb : ∀ k ∈ s, b ≤ k) :
    ∑ k ∈ s, t ^ (k - b) ≤ (1 - t)⁻¹ := by
  classical
  have hinj : Set.InjOn (fun k : ℤ => (k - b).toNat) (s : Set ℤ) := by
    intro k hk l hl he
    have hek := Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))
    have hel := Int.toNat_of_nonneg (sub_nonneg.mpr (hb l hl))
    have he' := congrArg (fun m : ℕ => (m : ℤ)) he
    rw [hek, hel] at he'
    omega
  have hs : ∑ k ∈ s, t ^ (k - b) = ∑ m ∈ s.image (fun k => (k - b).toNat), t ^ m := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hb k hk))]
  rw [hs]
  exact ((summable_geometric_of_lt_one ht0 ht1).sum_le_tsum _
    (fun m _ => pow_nonneg ht0 m)).trans_eq (tsum_geometric_of_lt_one ht0 ht1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem low_scale_square_sum {s : Finset ℤ} {j L : ℤ}
    (hs : ∀ k ∈ s, k ≤ j - L) :
    ∑ k ∈ s, ((2 : ℝ) ^ (k - j)) ^ 2 ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
  have he (k : ℤ) : ((2 : ℝ) ^ (k - j)) ^ 2 =
      ((2 : ℝ) ^ (-L)) ^ 2 * (1 / 4 : ℝ) ^ ((j - L) - k) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (finite_geometric_lower (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hs)
    (sq_nonneg ((2 : ℝ) ^ (-L)))
  simpa only [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num, mul_comm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem high_scale_square_sum {s : Finset ℤ} {j L : ℤ}
    (hs : ∀ k ∈ s, j + L ≤ k) :
    ∑ k ∈ s, ((2 : ℝ) ^ (-(k - j))) ^ 2 ≤ (4 / 3 : ℝ) * ((2 : ℝ) ^ (-L)) ^ 2 := by
  have he (k : ℤ) : ((2 : ℝ) ^ (-(k - j))) ^ 2 =
      ((2 : ℝ) ^ (-L)) ^ 2 * (1 / 4 : ℝ) ^ (k - (j + L)) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left
    (finite_geometric_upper (t := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hs)
    (sq_nonneg ((2 : ℝ) ^ (-L)))
  simpa only [show (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 by norm_num, mul_comm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem middle_window_card {s : Finset ℤ} {j L : ℤ} :
    (s.filter (fun k => j - L < k ∧ k < j + L)).card ≤ (2 * L).toNat := by
  classical
  have hsub : s.filter (fun k => j - L < k ∧ k < j + L) ⊆ Finset.Ioo (j - L) (j + L) := by
    intro k hk
    exact Finset.mem_Ioo.mpr (Finset.mem_filter.mp hk).2
  have h := Finset.card_le_card hsub
  rw [Int.card_Ioo] at h
  exact h.trans (Int.toNat_le_toNat (by omega))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_dyadic_reference {r : ℝ} (hr : 0 < r) :
    ∃ j : ℤ, 1 / 2 < (2 : ℝ) ^ j * r ∧ (2 : ℝ) ^ j * r ≤ 1 := by
  obtain ⟨k, hklo, hkhi⟩ := exists_mem_Ico_zpow (inv_pos.mpr hr) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_, ?_⟩
  · have h := (mul_lt_mul_iff_of_pos_right hr).mpr hkhi
    rw [inv_mul_cancel₀ hr.ne', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h
    nlinarith
  · have h := (mul_le_mul_iff_of_pos_right hr).mpr hklo
    rwa [inv_mul_cancel₀ hr.ne'] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_scale_identity (k j : ℤ) (r : ℝ) :
    (2 : ℝ) ^ k * r = (2 : ℝ) ^ (k - j) * ((2 : ℝ) ^ j * r) := by
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  omega

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reference_scale_upper {j : ℤ} {r : ℝ}
    (hj : (2 : ℝ) ^ j * r ≤ 1) (k : ℤ) :
    (2 : ℝ) ^ k * r ≤ (2 : ℝ) ^ (k - j) := by
  rw [dyadic_scale_identity k j r]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hj
    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k - j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reference_scale_unit {k j : ℤ} {r : ℝ}
    (hj : (2 : ℝ) ^ j * r ≤ 1) (hk : k ≤ j) :
    (2 : ℝ) ^ k * r ≤ 1 := by
  apply (reference_scale_upper hj k).trans
  simpa only [zpow_zero] using zpow_le_zpow_right₀
    (by norm_num : (1 : ℝ) ≤ 2) (show k - j ≤ 0 by omega)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reference_tail_inverse {j : ℤ} {r : ℝ}
    (hj : 1 / 2 < (2 : ℝ) ^ j * r) (k : ℤ) :
    ((2 : ℝ) ^ k * (2 * r))⁻¹ ≤ (2 : ℝ) ^ (-(k - j)) := by
  have hpos : 0 < (2 : ℝ) ^ (k - j) := zpow_pos (by norm_num) _
  have h : (2 : ℝ) ^ (k - j) ≤ (2 : ℝ) ^ k * (2 * r) := by
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * ((2 : ℝ) ^ j * r) by linarith) hpos.le
    calc
      _ ≤ (2 : ℝ) ^ (k - j) * (2 * ((2 : ℝ) ^ j * r)) := by simpa only [mul_one] using hh
      _ = _ := by rw [dyadic_scale_identity k j (2 * r)]; ring
  rw [zpow_neg]
  exact inv_anti₀ hpos h

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0088

noncomputable section WrapFile0093
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem average_le_ballMaximal_of_volume_ratio {n : ℕ}
    (f : Space n → ℝ≥0∞) {Q : Set (Space n)}
    (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q) :
    (∫⁻ x in Q, f x) / volume Q ≤ D * ballMaximal volume f z := by
  have hb := euclidean_ball_finite_pos c (nonempty_ball.mp ⟨z, hz⟩)
  have havg : (∫⁻ x in ball c R, f x) ≤ ballMaximal volume f z * volume (ball c R) := by
    apply (ENNReal.div_le_iff_le_mul (.inl hb.1) (.inl hb.2)).mp
    exact le_iSup_of_le (c, R) (le_iSup_of_le hz le_rfl)
  apply (ENNReal.div_le_iff_le_mul (.inl hQ0) (.inl hQtop)).mpr
  calc
    _ ≤ ∫⁻ x in ball c R, f x := lintegral_mono' (Measure.restrict_mono_set _ hQball) le_rfl
    _ ≤ ballMaximal volume f z * volume (ball c R) := havg
    _ ≤ ballMaximal volume f z * (D * volume Q) := mul_le_mul_right hvol _
    _ = _ := by ac_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem middle_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (u : I → Space n → H) (hu : ∀ i, Measurable (u i))
    {Q : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x))) / volume Q ≤
      (D ^ (1 / 2 : ℝ) * (Fintype.card I : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p) := by
  have hm : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) /
      volume Q ≤ D * ∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z := by
    simp_rw [enorm_vectorNorm_sq]
    rw [lintegral_finsetSum Finset.univ (fun i _ => (hu i).enorm.pow_const 2),
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [div_eq_mul_inv] using average_le_ballMaximal_of_volume_ratio
      (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) hQ0 hQtop hQball hz hvol
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => u i x)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm u hu).ennreal_ofReal Q hQ0 hQtop
    _ ≤ (D * ∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hm (by positivity)
    _ = D ^ (1 / 2 : ℝ) * (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^
        (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ D ^ (1 / 2 : ℝ) * ((Fintype.card I : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) := by
      apply mul_le_mul_right
      simpa only [Finset.card_univ] using finite_middle_holder Finset.univ
        (fun i => ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) hp
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_vectorNorm_mask_sq {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] (v : I → H) (P : I → Prop) [DecidablePred P] :
    ENNReal.ofReal (vectorNorm (fun i => if P i then v i else 0)) ^ (2 : ℝ) =
      ∑ i ∈ Finset.univ.filter P, ‖v i‖ₑ ^ (2 : ℝ) := by
  rw [enorm_vectorNorm_sq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : P i <;> simp [h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem masked_middle_vector_average {n : ℕ} {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (u : I → Space n → H) (hu : ∀ i, Measurable (u i))
    (P : I → Prop) [DecidablePred P]
    {Q : Set (Space n)} (hQ0 : volume Q ≠ 0) (hQtop : volume Q ≠ ∞)
    {c z : Space n} {R : ℝ} (hQball : Q ⊆ ball c R) (hz : z ∈ ball c R)
    {D : ℝ≥0∞} (hvol : volume (ball c R) ≤ D * volume Q)
    {p : ℝ} (hp : 2 ≤ p) :
    (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0))) / volume Q ≤
      (D ^ (1 / 2 : ℝ) * ((Finset.univ.filter P).card : ℝ≥0∞) ^ (1 / 2 - 1 / p)) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p) := by
  let s := Finset.univ.filter P
  have hum (i : I) : Measurable (fun x => if P i then u i x else 0) := by
    by_cases h : P i <;> simp only [h, ite_true, ite_false]
    · exact hu i
    · exact measurable_const
  have hm : (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0)) ^ (2 : ℝ)) /
      volume Q ≤ D * ∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z := by
    simp_rw [enorm_vectorNorm_mask_sq]
    rw [lintegral_finsetSum s (fun i _ => (hu i).enorm.pow_const 2),
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [div_eq_mul_inv] using average_le_ballMaximal_of_volume_ratio
      (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) hQ0 hQtop hQball hz hvol
  have hsum : (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ≤
      ∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => bot_le)
  calc
    _ ≤ ((∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => if P i then u i x else 0)) ^ (2 : ℝ)) /
        volume Q) ^ (1 / 2 : ℝ) :=
      set_average_le_square_root volume _ (measurable_vectorNorm _ hum).ennreal_ofReal Q hQ0 hQtop
    _ ≤ (D * ∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hm (by positivity)
    _ = D ^ (1 / 2 : ℝ) * (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z) ^
        (1 / 2 : ℝ) := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ D ^ (1 / 2 : ℝ) * ((s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i ∈ s, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
      mul_le_mul_right (finite_middle_holder s _ hp) _
    _ ≤ D ^ (1 / 2 : ℝ) * ((s.card : ℝ≥0∞) ^ (1 / 2 - 1 / p) *
        (∑ i, ballMaximal volume (fun x => ‖u i x‖ₑ ^ (2 : ℝ)) z ^ (p / 2)) ^ (1 / p)) :=
      mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow hsum (by positivity)) _) _
    _ = _ := (mul_assoc _ _ _).symm

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0093

noncomputable section WrapFile0091
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vector_oscillation_le_four {I H : Type*} [Fintype I] [SeminormedAddCommGroup H]
    (u w a b c d : I → H) (he : ∀ i, u i - w i = a i + b i + c i + d i) :
    |vectorNorm u - vectorNorm w| ≤
      vectorNorm a + vectorNorm b + vectorNorm c + vectorNorm d := by
  apply (abs_vectorNorm_sub_le u w).trans
  simpa only [funext he] using vectorNorm_four_add_le a b c d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem set_average_le_const {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) {f : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ x ∈ Q, f x ≤ C) : (∫⁻ x in Q, f x ∂μ) / μ Q ≤ C := by
  calc
    _ ≤ (∫⁻ _x in Q, C ∂μ) / μ Q := ENNReal.div_le_div_right
      (lintegral_mono_ae (by filter_upwards [ae_restrict_mem hQ] with x hx using hf x hx)) _
    _ = _ := by rw [setLIntegral_const, ENNReal.mul_div_cancel_right hQ0 hQtop]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem centered_vector_average_le_four {X I H : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure X) {Q : Set X} (hQ : MeasurableSet Q)
    (u a b c d : I → X → H) (w : I → H)
    (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hc : ∀ i, Measurable (c i)) (_ : ∀ i, Measurable (d i))
    (he : ∀ x ∈ Q, ∀ i, u i x - w i = a i x + b i x + c i x + d i x) :
    (∫⁻ x in Q, ‖vectorNorm (fun i => u i x) - vectorNorm w‖ₑ ∂μ) / μ Q ≤
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => a i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => b i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => c i x)) ∂μ) / μ Q +
      (∫⁻ x in Q, ENNReal.ofReal (vectorNorm (fun i => d i x)) ∂μ) / μ Q := by
  have hp (x : X) (hx : x ∈ Q) : ‖vectorNorm (fun i => u i x) - vectorNorm w‖ₑ ≤
      ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x)) +
      ENNReal.ofReal (vectorNorm (fun i => c i x)) +
      ENNReal.ofReal (vectorNorm (fun i => d i x)) := by
    have h := ENNReal.ofReal_le_ofReal (vector_oscillation_le_four
      (fun i => u i x) w (fun i => a i x) (fun i => b i x)
      (fun i => c i x) (fun i => d i x) (he x hx))
    simpa only [← Real.norm_eq_abs, ofReal_norm,
      ENNReal.ofReal_add (add_nonneg (add_nonneg (vectorNorm_nonneg _)
        (vectorNorm_nonneg _)) (vectorNorm_nonneg _)) (vectorNorm_nonneg _),
      ENNReal.ofReal_add (add_nonneg (vectorNorm_nonneg _) (vectorNorm_nonneg _)) (vectorNorm_nonneg _),
      ENNReal.ofReal_add (vectorNorm_nonneg _) (vectorNorm_nonneg _)] using h
  have h := ENNReal.div_le_div_right
    (lintegral_mono_ae (μ := μ.restrict Q)
      (by filter_upwards [ae_restrict_mem hQ] with x hx using hp x hx)) (μ Q)
  have hma := (measurable_vectorNorm a ha).ennreal_ofReal
  have hmb := (measurable_vectorNorm b hb).ennreal_ofReal
  have hmc := (measurable_vectorNorm c hc).ennreal_ofReal
  have hmab : Measurable (fun x => ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x))) := hma.add hmb
  have hmabc : Measurable (fun x => ENNReal.ofReal (vectorNorm (fun i => a i x)) +
      ENNReal.ofReal (vectorNorm (fun i => b i x)) +
      ENNReal.ofReal (vectorNorm (fun i => c i x))) := hmab.add hmc
  rw [lintegral_add_left hmabc,
    lintegral_add_left hmab, lintegral_add_left hma,
    ENNReal.add_div, ENNReal.add_div, ENNReal.add_div] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def lowScaleCenter {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if k i ≤ j - L then u i else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def lowScaleDifference {I H : Type*} [Sub H] [Zero H]
    (k : I → ℤ) (j L : ℤ) (u v : I → H) : I → H :=
  fun i => if k i ≤ j - L then u i - v i else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def middleScaleTerm {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if j - L < k i ∧ k i < j + L then u i else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def highScaleTerm {I H : Type*} [Zero H]
    (k : I → ℤ) (j L : ℤ) (u : I → H) : I → H :=
  fun i => if j + L ≤ k i then u i else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scale_decomposition {I H : Type*} [AddCommGroup H]
    (k : I → ℤ) {j L : ℤ} (hL : 0 < L) (u v a b : I → H)
    (he : ∀ i, j + L ≤ k i → u i = a i + b i) (i : I) :
    u i - lowScaleCenter k j L v i =
      lowScaleDifference k j L u v i + middleScaleTerm k j L u i +
      highScaleTerm k j L a i + highScaleTerm k j L b i := by
  dsimp only [lowScaleCenter, lowScaleDifference, middleScaleTerm, highScaleTerm]
  by_cases hlo : k i ≤ j - L
  · have hmid : ¬ (j - L < k i ∧ k i < j + L) := by omega
    have hhi : ¬ j + L ≤ k i := by omega
    simp [hlo, hmid, hhi]
  · by_cases hhi : j + L ≤ k i
    · have hmid : ¬ (j - L < k i ∧ k i < j + L) := by omega
      simp [hlo, hmid, hhi, he i hhi]
    · have hmid : j - L < k i ∧ k i < j + L := by omega
      simp [hlo, hmid, hhi]

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0091

noncomputable section WrapFile0087
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set Metric
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem low_convolution_on_cube {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Q : BoxIntegral.Box (Fin n)) {s a q C : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    (ha : 0 < a) (hq : 0 < q) (hC : 0 ≤ C)
    (has : a * (2 * (n : ℝ) * s) ≤ 1)
    {K : Space n → H} (hKd : Differentiable ℝ K)
    (hK : ∀ u, ‖fderiv ℝ K u‖ ≤ C * (a ^ n * a) * (a * ‖u‖ + 1) ^ (-q))
    (hB : BddAbove (range fun x => ‖K x‖))
    {f : Space n → ℂ} (hfm : Measurable f) (hfi : Integrable f)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    ‖convolveKernel K f x - convolveKernel K f (cubeCorner Q)‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * a * ((n : ℝ) * s)) *
        (polynomialKernelMass n q * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  have hxz : a * dist x z ≤ 1 :=
    (mul_le_mul_of_nonneg_left (dist_le_cube_diameter Q hs.le hside hx hz) ha.le).trans has
  have hcz : a * dist (cubeCorner Q) z ≤ 1 := by
    rw [dist_comm]
    apply (mul_le_mul_of_nonneg_left (dist_cubeCorner_le Q hs.le hside hz) ha.le).trans
    have hns : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs.le
    nlinarith
  have h := convolution_variation_le_maximal ha hq hC hKd hK hfm hxz hcz
    (integrable_convolveKernel_integrand hfi hKd.continuous hB x)
    (integrable_convolveKernel_integrand hfi hKd.continuous hB (cubeCorner Q))
  refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_left (dist_cubeCorner_le Q hs.le hside hx) (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tail_convolution_on_cube {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (Q : BoxIntegral.Box (Fin n)) {s a q r C : ℝ}
    (hs : 0 < s) (hside : ∀ i, Q.upper i - Q.lower i = s)
    (ha : 0 < a) (hr : 0 < r) (hqr : r ≤ q) (hC : 0 ≤ C)
    {K : Space n → H}
    (hK : ∀ u, ‖K u‖ ≤ C * a ^ n * (a * ‖u‖ + 1) ^ (-q))
    {f : Space n → ℂ} (hf : Measurable f)
    {x z : Space n} (hx : x ∈ euclideanBox Q) (hz : z ∈ euclideanBox Q) :
    ‖convolveKernel K ((ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s)))ᶜ.indicator f) x‖ₑ ≤
      ENNReal.ofReal (C * 2 ^ q * (a * (4 * (((n : ℝ) + 1) * s))) ^ (r - q)) *
        (polynomialKernelMass n r * ballMaximal volume (fun y => ‖f y‖ₑ) z) := by
  let P := ball (cubeCorner Q) (8 * (((n : ℝ) + 1) * s))
  have hP : MeasurableSet P := isOpen_ball.measurableSet
  have hxz : dist x z ≤ (4 * (((n : ℝ) + 1) * s)) / 2 :=
    (dist_le_cube_diameter Q hs.le hside hx hz).trans (by nlinarith)
  have h := tail_convolution_le_maximal ha (by positivity : 0 < 4 * (((n : ℝ) + 1) * s))
    hr hqr hC hK (hf.indicator hP.compl) hxz
    (fun y hy => complement_enlarged_ball_vanishes Q hs hside hz f hy)
  apply h.trans
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply ballMaximal_mono
  intro y
  by_cases hy : y ∈ Pᶜ
  · simp only [indicator_of_mem hy]
    exact le_rfl
  · simp only [indicator_of_notMem hy, enorm_zero]
    exact bot_le

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0087

noncomputable section WrapFile0099
namespace OAI.Analysis.Fourier.SquareFunction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_logarithmic_window {N δ : ℝ} (hN : 0 ≤ N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℤ, 0 < L ∧ (2 : ℝ) ^ (-L) ≤ δ ^ (N + 1) ∧
      ((2 * L).toNat : ℝ) ≤
        (2 * (N + 1) / Real.log 2 + 4) * (1 + Real.log (1 / δ)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hδ1))
  let x := (N + 1) * Real.log (1 / δ) / Real.log 2
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  let L : ℤ := ⌈x⌉ + 1
  have hL : 0 < L := by
    have hc : (0 : ℤ) ≤ ⌈x⌉ := Int.ceil_nonneg hx
    dsimp only [L]
    omega
  have hxL : x ≤ (L : ℝ) := by
    have hc := Int.le_ceil x
    dsimp only [L]
    push_cast
    linarith
  have hLx : (L : ℝ) ≤ x + 2 := by
    have hc := Int.ceil_lt_add_one x
    dsimp only [L]
    push_cast
    linarith
  refine ⟨L, hL, ?_, ?_⟩
  · have hmul := (div_le_iff₀ hlog).mp hxL
    change (N + 1) * Real.log (1 / δ) ≤ (L : ℝ) * Real.log 2 at hmul
    rw [one_div, Real.log_inv] at hmul
    have he : Real.log 2 * (-(L : ℝ)) ≤ Real.log δ * (N + 1) := by nlinarith
    calc
      (2 : ℝ) ^ (-L) = Real.exp (Real.log 2 * (-(L : ℝ))) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        push_cast
        rfl
      _ ≤ Real.exp (Real.log δ * (N + 1)) := Real.exp_le_exp.mpr he
      _ = δ ^ (N + 1) := (Real.rpow_def_of_pos hδ (N + 1)).symm
  · have hcast : ((2 * L).toNat : ℝ) = 2 * (L : ℝ) := by
      have he : ((2 * L).toNat : ℤ) = 2 * L := Int.toNat_of_nonneg (by omega)
      exact_mod_cast he
    rw [hcast]
    have hc : 0 ≤ 2 * (N + 1) / Real.log 2 := by positivity
    have hh := mul_nonneg hc hlogδ
    have h₂ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlogδ
    dsimp only [x] at hLx
    ring_nf at hLx hc hh h₂ ⊢
    nlinarith

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0099
