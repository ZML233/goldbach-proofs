import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor001

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.LocalLimitTheorem =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/LowFrequency/LocalLimitTheorem.lean to the community modules.


namespace AllScalesEPSElliott

open Set MeasureTheory Complex Real
open scoped FourierTransform

private theorem mass_summable (μ : Measure ℤ) [IsFiniteMeasure μ] :
    Summable (fun j : ℤ ↦ μ.real {j}) := by
  refine summable_of_sum_le (c := μ.real univ) (fun _ ↦ measureReal_nonneg) (fun s ↦ ?_)
  rw [sum_measureReal_singleton]
  exact measureReal_mono (subset_univ _)

/-- One full period of an integer-valued law's characteristic function,
extended by zero outside the period for comparison with a real Gaussian. -/
noncomputable def latticeWindow (μ : Measure ℤ) (a : ℝ) : ℂ :=
  (Ioc (-(1/2) : ℝ) (1/2)).indicator
    (fun u ↦ charFun (μ.map ((↑) : ℤ → ℝ)) (2 * π * u)) a

private theorem circle_char (μ : Measure ℤ) [IsFiniteMeasure μ] (a : ℝ) :
    (∑' j : ℤ, fourier j (a : UnitAddCircle) • (μ.real {j} : ℂ)) =
      charFun (μ.map ((↑) : ℤ → ℝ)) (2 * π * a) := by
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  rw [integral_countable]
  · apply tsum_congr
    intro j
    rw [fourier_coe_apply, smul_eq_mul, Complex.real_smul, mul_comm]
    congr 2
    push_cast
    ring
  · apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    filter_upwards with j
    simp [Complex.norm_exp]

/-- Exact Fourier inversion at every lattice point. -/
theorem lattice_fourier_inversion (μ : Measure ℤ) [IsFiniteMeasure μ] (m : ℤ) :
    (μ.real {m} : ℂ) = ∫ a : ℝ, additiveChar a (-m) * latticeWindow μ a := by
  let c (j : ℤ) : ℂ := μ.real {j}
  have h : Summable (fun j ↦ ‖c j‖) := by
    simpa [c, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using mass_summable μ
  have hi := congrFun (fourierCoeff_tsum_fourier_smul (T := (1 : ℝ)) h) m
  rw [fourierCoeff_eq_intervalIntegral _ m (-(1/2))] at hi
  norm_num only [one_div_one, one_smul] at hi
  rw [intervalIntegral.integral_of_le (by norm_num)] at hi
  change c m = _
  rw [← hi]
  calc
    _ = ∫ a in Ioc (-(1/2) : ℝ) (1/2), additiveChar a (-m) *
        charFun (μ.map ((↑) : ℤ → ℝ)) (2 * π * a) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro a _
      dsimp only
      rw [show (∑' j : ℤ, fourier j (a : UnitAddCircle) • c j) = _ from circle_char μ a,
        fourier_coe_apply, smul_eq_mul]
      congr 2
      simp; ring
    _ = _ := by
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with a
      by_cases ha : a ∈ Ioc (-(1/2) : ℝ) (1/2) 
      · simp only [latticeWindow, indicator_of_mem ha]
      · simp only [latticeWindow, indicator_of_notMem ha, mul_zero]

private theorem window_integrable (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    Integrable (latticeWindow μ) := by
  unfold latticeWindow
  rw [integrable_indicator_iff measurableSet_Ioc]
  have : IsProbabilityMeasure (μ.map ((↑) : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  apply Integrable.of_bound ((measurable_charFun.comp (by fun_prop)).aestronglyMeasurable) 1
  exact .of_forall (fun _ ↦ norm_charFun_le_one _)

noncomputable def lltGaussian (s a : ℝ) : ℂ := Real.exp (-(4 * π ^ 2) * (s*a)^2)

private theorem lltGaussian_integrable (s : ℝ) (hs : 0 < s) : Integrable (lltGaussian s) := by
  have H := (integrable_exp_neg_mul_sq (b := 4 * π ^ 2 * s^2) (by positivity)).ofReal (𝕜 := ℂ)
  convert H using 1
  ext x
  dsimp [lltGaussian]
  congr 2
  ring

private theorem gaussian_coefficient {s : ℝ} (hs : 0 < s) (m : ℤ) :
    (∫ a : ℝ, additiveChar a (-m) * lltGaussian s a) =
      ↑(1 / (s * (2 * Real.sqrt π)) * Real.exp (-((m : ℝ) / s)^2 / 4)) := by
  let f (x : ℝ) := Complex.exp (-(4 * (π : ℂ)^2) * x^2 - 2 * π * I * ((m : ℝ) / s) * x)
  have hf (a : ℝ) : additiveChar a (-m) * lltGaussian s a = f (s*a) := by
    simp only [additiveChar, lltGaussian, Complex.ofReal_exp, ← Complex.exp_add, f]
    congr 1
    push_cast
    field_simp [(Complex.ofReal_ne_zero.mpr hs.ne')]
    ring
  simp_rw [hf]
  have hg := llt_gaussian_integral ((m : ℝ) / s)
  simp only [Complex.ofReal_div, Complex.ofReal_intCast] at hg
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), Complex.real_smul]
  unfold f
  push_cast
  rw [hg]
  push_cast
  ring

/-- A single L¹ Fourier error controls the Gaussian approximation at every
integer m. The window includes the complete centered fundamental domain. -/
theorem lattice_uniform_gaussian_error (μ : Measure ℤ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (m : ℤ) :
    |μ.real {m} - 1 / (s * (2 * Real.sqrt π)) * Real.exp (-((m : ℝ) / s)^2 / 4)| ≤
      ∫ a : ℝ, ‖latticeWindow μ a - lltGaussian s a‖ := by
  have hu (a : ℝ) : ‖additiveChar a (-m)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hint (f : ℝ → ℂ) (hf : Integrable f) :
      Integrable (fun a ↦ additiveChar a (-m) * f a) :=
    hf.bdd_mul (by unfold additiveChar; fun_prop) (.of_forall (fun a ↦ (hu a).le))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, lattice_fourier_inversion,
    ← gaussian_coefficient hs, ← integral_sub (hint _ (window_integrable μ))
      (hint _ (lltGaussian_integrable s hs))]
  convert norm_integral_le_integral_norm _ using 2
  funext a
  rw [← mul_sub, norm_mul, hu, one_mul]

end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.JumpEstimates =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/LowFrequency/JumpEstimates.lean to the community modules.


namespace AllScalesEPSElliott

open Real

private theorem factor_bounds (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/4)
    (t : ℝ) : 0 ≤ jumpFactor mode r t ∧ jumpFactor mode r t ≤ 1 - r*(1-cos t) := by
  let d := 1 - cos t
  have hd : 0 ≤ d := sub_nonneg.mpr (cos_le_one t)
  have hd2 : d ≤ 2 := by dsimp [d]; linarith [neg_one_le_cos t]
  change 0 ≤ _ ∧ _ ≤ 1 - r*d
  cases mode
  · let den := (1-r)^2 + 2*r*d
    have h1 : 0 < 1-r := by linarith
    have hden : 0 < den := add_pos_of_pos_of_nonneg (sq_pos_of_pos h1) (by positivity)
    change 0 ≤ 1 - 2*r*(1+r)*d / den ∧ 1 - 2*r*(1+r)*d / den ≤ 1-r*d
    constructor
    · apply sub_nonneg.mpr
      rw [div_le_one hden]
      dsimp [den]
      nlinarith only [mul_le_mul_of_nonneg_left hd2 (sq_nonneg r),
        mul_nonneg (show 0 ≤ 1-3*r by linarith) (show 0 ≤ 1+r by positivity)]
    · apply sub_le_sub_left
      rw [le_div_iff₀ hden]
      have hD : den ≤ 2*(1+r) := by
        dsimp [den]
        nlinarith only [mul_le_mul_of_nonneg_left hd2 hr, mul_nonneg hr (show 0 ≤ 1-r by linarith), h]
      nlinarith only [mul_le_mul_of_nonneg_left hD (mul_nonneg hr hd)]
  · change 0 ≤ 1-2*r*d ∧ 1-2*r*d ≤ 1-r*d
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hd2 hr, h, mul_nonneg hr hd]

/-- Exponential decay of the prime product throughout the fundamental domain.
Taking t=2π α gives exp(-8 α² ∑1/p). -/
theorem jump_product_decay {ι : Type*} (S : Finset ι) (mode : PrimeCountMode) (r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i) (h : ∀ i ∈ S, r i ≤ 1/4) {t : ℝ} (ht : |t| ≤ π) :
    |∏ i ∈ S, jumpFactor mode (r i) t| ≤ exp (-(2/π^2)*t^2 * ∑ i ∈ S, r i) := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun i hi ↦ (factor_bounds mode (hr i hi) (h i hi) t).1)]
  calc
    _ ≤ ∏ i ∈ S, exp (-(2/π^2)*t^2 * r i) := by
      apply Finset.prod_le_prod₀ (fun i hi ↦ (factor_bounds mode (hr i hi) (h i hi) t).1)
      intro i hi
      apply (factor_bounds mode (hr i hi) (h i hi) t).2.trans
      apply (Real.one_sub_le_exp_neg _).trans
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left (cos_le_one_sub_mul_cos_sq ht) (hr i hi)]
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

private theorem cosine_loss (t : ℝ) :
    |t^2 - 2 * (1 - cos t)| ≤ t^4 / 12 := by
  let x := t/2
  have hs : sin x ^ 2 = (1-cos t)/2 := by
    rw [Real.sin_sq_eq_half_sub, show 2*x=t by dsimp [x]; ring]
    ring
  have hsum : |x + sin x| ≤ 2 * |x| := by
    linarith [abs_add_le x (sin x), Real.abs_sin_le_abs (x := x)]
  have heq : t^2 - 2*(1-cos t) = 4*((x-sin x)*(x+sin x)) := by
    dsimp [x] at hs ⊢
    linarith only [hs, show (t/2 - sin (t/2))*(t/2 + sin (t/2)) =
      (t/2)^2 - sin (t/2)^2 by ring]
  rw [heq, abs_mul, abs_mul]
  calc
    _ ≤ |(4 : ℝ)| * ((|x|^3 / 6) * (2*|x|)) := by
      gcongr
      · exact Real.abs_sub_sin_le x
    _ = _ := by
      dsimp [x]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc _ = |t|^4/12 := by ring
           _ = _ := by rw [show |t|^4 = (|t|^2)^2 by ring, sq_abs]; ring

private theorem total_factor_remainder {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/4) (t : ℝ) :
    |jumpFactor .total r t - (1 - 2*r*(1-cos t))| ≤ 12*r^2 * (1-cos t) := by
  let d := 1 - cos t
  have hd : 0 ≤ d := sub_nonneg.mpr (cos_le_one t)
  have hd2 : d ≤ 2 := by dsimp [d]; linarith [neg_one_le_cos t]
  let den := (1-r)^2 + 2*r*d
  have h1 : 3/4 ≤ 1-r := by linarith
  have hden : 1/2 ≤ den := by
    dsimp [den]; nlinarith only [mul_self_le_mul_self (by norm_num) h1, mul_nonneg hr hd]
  have hgap : |den-(1+r)| ≤ 3*r := by
    rw [abs_le]; dsimp [den]
    constructor <;> nlinarith only [mul_nonneg hr hd, mul_le_mul_of_nonneg_left hd2 hr,
      mul_nonneg hr (show 0 ≤ 1-r by linarith), sq_nonneg r, hr]
  have hD : 0 < den := by linarith
  have he : jumpFactor .total r t - (1-2*r*d) = (2*r*d)*(den-(1+r))/den := by
    change 1-2*r*(1+r)*d/den - (1-2*r*d) = _
    field_simp; ring
  change |_ - (1-2*r*d)| ≤ 12*r^2*d
  rw [he, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*r*d), abs_of_pos hD, div_le_iff₀ hD]
  nlinarith only [mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2*r*d by positivity),
    mul_le_mul_of_nonneg_left hden (show 0 ≤ 12*r^2*d by positivity)]

/-- Per-prime quadratic approximation with explicit small-frequency remainder. -/
theorem jump_factor_gaussian_error (mode : PrimeCountMode) {r t : ℝ}
    (hr : 0 ≤ r) (h : r ≤ 1/4) (ht : |t| ≤ 1) :
    |jumpFactor mode r t - exp (-r*t^2)| ≤ 6*r^2*t^2 + 2*r*t^4 := by
  have h₂ : |jumpFactor mode r t - (1-2*r*(1-cos t))| ≤ 6*r^2*t^2 := by
    cases mode
    · exact (total_factor_remainder hr h t).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t))
          (sq_nonneg r)])
    · simp only [jumpFactor, sub_self, abs_zero]; positivity
  have h₃ : |(1-2*r*(1-cos t))-(1-r*t^2)| ≤ r*t^4/12 := by
    rw [show (1-2*r*(1-cos t))-(1-r*t^2) = r*(t^2-2*(1-cos t)) by ring,
      abs_mul, abs_of_nonneg hr]
    linarith only [mul_le_mul_of_nonneg_left (cosine_loss t) hr]
  have htt : t^2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hx : |-(r*t^2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left htt hr, h]
  have h₄ := Real.abs_exp_sub_one_sub_id_le hx
  have h₅ := abs_sub_le (jumpFactor mode r t) (1-2*r*(1-cos t)) (exp (-r*t^2))
  have h₆ := abs_sub_le (1-2*r*(1-cos t)) (1-r*t^2) (exp (-r*t^2))
  rw [neg_mul] at h₅ h₆ ⊢
  rw [show exp (-(r*t^2))-1- -(r*t^2) = -(1-r*t^2-exp (-(r*t^2))) by ring, abs_neg] at h₄
  nlinarith only [h₂, h₃, h₄, h₅, h₆,
    mul_nonneg (mul_nonneg hr (by linarith : 0 ≤ 1-r)) (show 0 ≤ t^4 by positivity),
    mul_nonneg hr (show 0 ≤ t^4 by positivity)]

private theorem prod_diff {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) (hg : ∀ i ∈ S, |g i| ≤ 1) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hf' (i) (hi : i ∈ S) := hf i (Finset.mem_insert_of_mem hi)
    have hg' (i) (hi : i ∈ S) := hg i (Finset.mem_insert_of_mem hi)
    have hpg : |∏ i ∈ S, g i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) hg'
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set F := ∏ i ∈ S, f i
    set G := ∏ i ∈ S, g i
    calc
      _ = |(f a-g a)*G + f a*(F-G)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hpg)
          ((mul_le_of_le_one_left (abs_nonneg _) (hf a (Finset.mem_insert_self ..))).trans (ih hf' hg'))

/-- Relative to the Gaussian of variance twice the prime reciprocal mass, the
error in the product has a Gaussian envelope even at the edge of the small arc. -/
theorem jump_product_gaussian_error {ι : Type*} (S : Finset ι) (mode : PrimeCountMode)
    (r : ι → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i) (h : ∀ i ∈ S, r i ≤ 1/4)
    {t : ℝ} (ht : |t| ≤ 1) :
    |(∏ i ∈ S, jumpFactor mode (r i) t) - exp (-t^2 * ∑ i ∈ S, r i)| ≤
      exp (-(2/π^2)*t^2 * ∑ i ∈ S, r i) *
        (18*t^2*(∑ i ∈ S, (r i)^2) + 6*t^4*(∑ i ∈ S, r i)) := by
  let c := 2/π^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : c ≤ 1 := by dsimp [c]; rw [div_le_one (by positivity)]; nlinarith [pi_gt_three]
  let k (i : ι) := exp (c*t^2*r i)
  let f (i : ι) := jumpFactor mode (r i) t
  let g (i : ι) := exp (-t^2*r i)
  have htt : t^2 ≤ 1 := by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hk (i : ι) : 0 < k i := exp_pos _
  have hk3 (i : ι) (hi : i ∈ S) : k i ≤ 3 := by
    apply LE.le.trans _ exp_one_lt_three.le
    apply exp_le_exp.mpr
    have H : c*t^2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) hc').trans htt
    exact (mul_le_of_le_one_left (hr i hi) H).trans ((h i hi).trans (by norm_num))
  have hf (i : ι) (hi : i ∈ S) : |k i * f i| ≤ 1 := by
    rw [abs_mul, abs_of_pos (hk i)]
    have H := jump_product_decay ({()} : Finset Unit) mode (fun _ ↦ r i)
      (fun _ _ ↦ hr i hi) (fun _ _ ↦ h i hi) (ht.trans (by linarith [pi_gt_three]))
    simp only [Finset.prod_singleton, Finset.sum_singleton] at H
    have heq : k i * exp (-(2/π^2)*t^2*r i) = 1 := by dsimp [k,c]; rw [← exp_add]; ring_nf; simp
    exact (mul_le_mul_of_nonneg_left H (hk i).le).trans_eq heq
  have hg (i : ι) (hi : i ∈ S) : |k i * g i| ≤ 1 := by
    dsimp [k,g]
    rw [← exp_add, abs_of_pos (exp_pos _), exp_le_one_iff]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc') (mul_nonneg (sq_nonneg t) (hr i hi))]
  have HE := prod_diff S _ _ hf hg
  have herr (i : ι) (hi : i ∈ S) : |k i*f i - k i*g i| ≤
      18*t^2*(r i)^2 + 6*t^4*r i := by
    rw [← mul_sub, abs_mul, abs_of_pos (hk i)]
    have H := jump_factor_gaussian_error mode (hr i hi) (h i hi) ht
    rw [show -r i*t^2 = -t^2*r i by ring] at H
    have := mul_le_mul (hk3 i hi) H (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith only [this]
  have HK : ∏ i ∈ S, k i = exp (c*t^2*∑ i ∈ S, r i) := by simp only [k, ← exp_sum, Finset.mul_sum]
  have HG : ∏ i ∈ S, g i = exp (-t^2*∑ i ∈ S, r i) := by simp only [g, ← exp_sum, Finset.mul_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← mul_sub, abs_mul, HK, abs_of_pos (exp_pos _), HG] at HE
  have HE' := HE.trans (Finset.sum_le_sum herr)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at HE'
  change _ ≤ exp (-c*t^2 * ∑ i ∈ S, r i) * _
  rw [show -c*t^2 * ∑ i ∈ S, r i = -(c*t^2*∑ i ∈ S, r i) by ring, exp_neg,
    inv_mul_eq_div, le_div_iff₀ (exp_pos _), mul_comm]
  exact HE'

/-- A finite set of small primes can be removed at frequency t at a cost
quadratic in t. This estimate also covers the exceptional primes 2 and 3. -/
theorem jump_product_near_one {ι : Type*} (S : Finset ι) (mode : PrimeCountMode) (r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i) (h : ∀ i ∈ S, r i ≤ 1/2) (t : ℝ) :
    |(∏ i ∈ S, jumpFactor mode (r i) t) - 1| ≤ 6*t^2 * ∑ i ∈ S, r i := by
  have hf (i : ι) (hi : i ∈ S) : |jumpFactor mode (r i) t| ≤ 1 := by
    have := jumpLaw_isProbability mode (hr i hi) (h i hi)
    have := (MeasureTheory.Measure.isProbabilityMeasure_map_iff
      (μ := jumpLaw mode (r i)) (measurable_of_countable ((↑) : ℤ → ℝ)).aemeasurable).mpr this
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← jump_char_eq_factor mode (hr i hi) (h i hi)]
    exact MeasureTheory.norm_charFun_le_one _
  have hi (i : ι) (hi : i ∈ S) : |jumpFactor mode (r i) t - 1| ≤ 6*t^2*r i := by
    have hd := sub_nonneg.mpr (cos_le_one t)
    have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
    have hh := h i hi
    have hp := hr i hi
    cases mode
    · let d := (1-r i)^2+2*r i*(1-cos t)
      have hd4 : 1/4 ≤ d := by
        dsimp [d]
        nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1/2)
          (show 1/2 ≤ 1-r i by linarith), mul_nonneg hp hd]
      have hpos : 0 < d := by linarith
      change |1 - 2*r i*(1+r i)*(1-cos t)/d - 1| ≤ _
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hpos]
      have hnum : 2*r i*(1+r i)*(1-cos t) ≤ (3/2)*r i*t^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hcos (mul_nonneg hp (show 0 ≤ 1+r i by positivity)),
          mul_le_mul_of_nonneg_left hh (mul_nonneg hp (sq_nonneg t))]
      nlinarith only [hnum, mul_le_mul_of_nonneg_left hd4 (show 0 ≤ 6*t^2*r i by positivity)]
    · dsimp [jumpFactor]
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hcos hp, mul_nonneg hp (sq_nonneg t)]
  have H := prod_diff S (fun i ↦ jumpFactor mode (r i) t) (fun _ ↦ 1) hf (by simp)
  simp only [Finset.prod_const_one] at H
  rw [Finset.mul_sum]
  exact H.trans (Finset.sum_le_sum hi)

end AllScalesEPSElliott
