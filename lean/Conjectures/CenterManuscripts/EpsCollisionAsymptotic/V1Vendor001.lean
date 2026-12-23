import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor000

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.PrimeJumps =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/LowFrequency/PrimeJumps.lean to the community modules.


namespace AllScalesEPSElliott

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

inductive PrimeCountMode where
  | total
  | distinct

/-- Probability of one signed jump of magnitude j, for j positive and r=1/p. -/
private noncomputable def jumpTail (mode : PrimeCountMode) (r : ℝ) (j : ℕ) : ℝ :=
  match mode with
  | .total => (1 - r) * r ^ j
  | .distinct => if j = 1 then r else 0

/-- Mass of a signed prime-factor difference at the given reciprocal prime. -/
noncomputable def jumpMass (mode : PrimeCountMode) (r : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then 1 - 2 * r else jumpTail mode r m.natAbs

private theorem tail_nonneg {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (mode : PrimeCountMode) (n : ℕ) : 0 ≤ jumpTail mode r n := by
  cases mode <;> simp only [jumpTail]
  · exact mul_nonneg (by linarith) (pow_nonneg hr _)
  · split <;> positivity

private theorem mass_nonneg {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (mode : PrimeCountMode) (m : ℤ) : 0 ≤ jumpMass mode r m := by
  unfold jumpMass
  split
  · linarith
  · exact tail_nonneg hr h _ _

private theorem mass_succ (mode : PrimeCountMode) (r : ℝ) (n : ℕ) :
    jumpMass mode r ((n : ℤ) + 1) = jumpTail mode r (n+1) := by
  have h : (n : ℤ) + 1 ≠ 0 := by omega
  rw [jumpMass, ite_eq_right h, ← Nat.cast_succ, Int.natAbs_natCast]

theorem jumpMass_neg (mode : PrimeCountMode) (r : ℝ) (m : ℤ) :
    jumpMass mode r (-m) = jumpMass mode r m := by simp [jumpMass]

private theorem tail_sum (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    HasSum (fun n : ℕ ↦ jumpTail mode r (n+1)) r := by
  have h1 : r < 1 := by linarith
  cases mode
  · have H := (hasSum_geometric_of_lt_one hr h1).mul_left ((1-r) * r)
    convert H using 1
    · ext n; simp only [jumpTail, pow_succ]; ring
    · field_simp [(sub_pos.mpr h1).ne']
  · simpa [jumpTail] using (hasSum_ite_eq (0 : ℕ) r)

theorem jumpMass_hasSum_one (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    HasSum (jumpMass mode r) 1 := by
  have hpos : HasSum (fun n : ℕ ↦ jumpMass mode r (n+1)) r := by
    simpa only [mass_succ] using tail_sum mode hr h
  have hneg : HasSum (fun n : ℕ ↦ jumpMass mode r (-(n+1))) r := by
    simpa only [jumpMass_neg] using hpos
  convert hpos.of_add_one_of_neg_add_one hneg using 1
  simp [jumpMass]; ring

/-- Discrete law on the integer lattice, with its canonical coordinate as the jump. -/
noncomputable def jumpLaw (mode : PrimeCountMode) (r : ℝ) : Measure ℤ :=
  Measure.sum fun j : ℤ ↦ ENNReal.ofReal (jumpMass mode r j) • Measure.dirac j

theorem jumpLaw_isProbability (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    IsProbabilityMeasure (jumpLaw mode r) :=
  (jumpMass_hasSum_one mode hr h).isProbabilityMeasure_sum_dirac (mass_nonneg hr h mode)

theorem jumpLaw_singleton (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (j : ℤ) : (jumpLaw mode r).real {j} = jumpMass mode r j := by
  rw [measureReal_def, jumpLaw, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (mass_nonneg hr h mode j)]

private theorem jump_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (f : ℤ → E) : (∫ j, f j ∂jumpLaw mode r) = ∑' j, jumpMass mode r j • f j := by
  rw [jumpLaw, integral_sum_dirac (by simp)]
  simp only [ENNReal.toReal_ofReal (mass_nonneg hr h ..)]

theorem jump_mean (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    (∫ j : ℤ, (j : ℝ) ∂jumpLaw mode r) = 0 := by
  rw [jump_integral mode hr h]
  let f (j : ℤ) := jumpMass mode r j * j
  change ∑' j, f j = 0
  have H := (Equiv.neg ℤ).tsum_eq f
  have heven (j : ℤ) : f (-j) = -f j := by simp [f, jumpMass_neg]
  simp only [Equiv.neg_apply, heven, tsum_neg] at H
  linarith

private noncomputable def halfVariance (mode : PrimeCountMode) (r : ℝ) : ℝ :=
  match mode with
  | .total => r * (1 + r) / (1-r)^2
  | .distinct => r

private theorem variance_tail_sum (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    HasSum (fun n : ℕ ↦ jumpMass mode r n * (n : ℝ)^2) (halfVariance mode r) := by
  cases mode
  · have h1 : r < 1 := by linarith
    have H := (hasSum_sq_mul_geometric_of_norm_lt_one (r := r)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using h1)).mul_left (1-r)
    convert H using 1
    · ext n
      cases n with
      | zero => simp
      | succ n => rw [Nat.cast_succ, mass_succ]; dsimp [jumpTail]; push_cast; ring
    · dsimp [halfVariance]
      field_simp [(sub_pos.mpr h1).ne']
  · convert hasSum_ite_eq (1 : ℕ) r using 1
    · ext n
      by_cases hn : n = 0
      · simp [hn]
      · by_cases h1 : n = 1 <;> simp [jumpMass, jumpTail, hn, h1]
    · rfl

theorem jump_variance (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    variance (fun j : ℤ ↦ (j : ℝ)) (jumpLaw mode r) =
      match mode with
      | .total => 2 * (r * (1+r) / (1-r)^2)
      | .distinct => 2 * r := by
  rw [variance_eq_integral (by fun_prop), jump_mean mode hr h]
  simp only [sub_zero]
  rw [jump_integral mode hr h]
  simp only [smul_eq_mul]
  have ht := variance_tail_sum mode hr h
  have hm : HasSum (fun n : ℕ ↦ jumpMass mode r (-(n : ℤ)) * ((-(n : ℤ) : ℤ) : ℝ)^2)
      (halfVariance mode r) := by simpa [jumpMass_neg] using ht
  have res := ht.of_nat_of_neg (f := fun j : ℤ ↦ jumpMass mode r j * (j : ℝ)^2) hm
  rw [res.tsum_eq]
  cases mode <;> simp [halfVariance] <;> ring

/-- The variance differs from 2/p by at most 24/p² for every prime p. -/
theorem jump_variance_error (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2) :
    |variance (fun j : ℤ ↦ (j : ℝ)) (jumpLaw mode r) - 2*r| ≤ 24*r^2 := by
  rw [jump_variance mode hr h]
  cases mode
  · have h1 : 0 < 1-r := by linarith
    have heq : 2 * (r * (1+r) / (1-r)^2) - 2*r = 2*r^2*(3-r)/(1-r)^2 := by
      field_simp [h1.ne']; ring
    have h3 : 0 ≤ 3-r := by linarith
    rw [heq, abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos h1)]
    have hx : (1/2 : ℝ)^2 ≤ (1-r)^2 := by gcongr; linarith
    have h' : 2*(3-r) ≤ 24*(1-r)^2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg r)]
  · simp; positivity

theorem prime_jump_cardinality_law (mode : PrimeCountMode) (p : ℕ) (hp : p.Prime) (m : ℤ) :
    (jumpLaw mode (p : ℝ)⁻¹).real {m} =
      if m = 0 then 1 - 2 / (p : ℝ)
      else match mode with
      | .total => (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ m.natAbs
      | .distinct => if m.natAbs = 1 then (p : ℝ)⁻¹ else 0 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [jumpLaw_singleton mode (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) h)]
  simp [jumpMass, jumpTail, div_eq_mul_inv]

/-- Product law on the integer-valued prime coordinates. -/
noncomputable def independentJumpLaw {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) : Measure (ι → ℤ) :=
  Measure.pi fun i ↦ jumpLaw mode (p i : ℝ)⁻¹

theorem prime_jumps_independent {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) :
    iIndepFun (fun i (ω : ι → ℤ) ↦ ω i) (independentJumpLaw mode p) := by
  let probs (i : ι) : IsProbabilityMeasure (jumpLaw mode (p i : ℝ)⁻¹) :=
    jumpLaw_isProbability mode (by positivity) (by
      have h : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
      rw [one_div]; exact inv_anti₀ (by norm_num) h)
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

theorem prime_jump_char_product {ι : Type*} [Fintype ι] (mode : PrimeCountMode)
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (t : ℝ) :
    charFun ((independentJumpLaw mode p).map (fun ω ↦ ∑ i, (ω i : ℝ))) t =
      ∏ i, charFun ((jumpLaw mode (p i : ℝ)⁻¹).map ((↑) : ℤ → ℝ)) t := by
  let probs (i : ι) : IsProbabilityMeasure (jumpLaw mode (p i : ℝ)⁻¹) :=
    jumpLaw_isProbability mode (by positivity) (by
      have h : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
      rw [one_div]; exact inv_anti₀ (by norm_num) h)
  have H := iIndepFun_pi (μ := fun i ↦ jumpLaw mode (p i : ℝ)⁻¹)
    (X := fun _ (j : ℤ) ↦ (j : ℝ)) (fun _ ↦ (measurable_of_countable _).aemeasurable)
  unfold independentJumpLaw
  have hm : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  have hc := congrFun (H.charFun_map_fun_sum_eq_prod
    (fun i ↦ (hm.comp (measurable_pi_apply i)).aemeasurable)) t
  simp only [Finset.prod_apply] at hc
  apply hc.trans
  apply Finset.prod_congr rfl
  intro i _
  have he := (measurePreserving_eval (fun i ↦ jumpLaw mode (p i : ℝ)⁻¹) i).map_eq
  rw [← he, Measure.map_map hm (show Measurable (Function.eval i : (ι → ℤ) → ℤ) from measurable_pi_apply i)]

/-- Real characteristic function of one prime jump at angular frequency t. -/
noncomputable def jumpFactor (mode : PrimeCountMode) (r t : ℝ) : ℝ :=
  match mode with
  | .distinct => 1 - 2*r*(1 - Real.cos t)
  | .total => 1 - 2*r*(1+r)*(1 - Real.cos t) / ((1-r)^2 + 2*r*(1-Real.cos t))

private noncomputable def oneSide (mode : PrimeCountMode) (r : ℝ) (z : ℂ) : ℂ :=
  match mode with
  | .distinct => r*z
  | .total => (1-r) * (r*z) / (1-r*z)

private theorem oneSide_sum (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun n : ℕ ↦ (jumpTail mode r (n+1) : ℂ) * z^(n+1)) (oneSide mode r z) := by
  cases mode
  · have hn : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      linarith
    convert (hasSum_geometric_of_norm_lt_one hn).mul_left ((1-r) * (r*z)) using 1
    · ext n
      simp only [jumpTail, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_pow, pow_succ, mul_pow]
      ring
    · rfl
  · convert hasSum_ite_eq (0 : ℕ) ((r : ℂ)*z) using 1
    · ext n
      by_cases hn : n = 0 <;> simp [jumpTail, hn]
    · rfl

theorem jump_char_eq_factor (mode : PrimeCountMode) {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 1/2)
    (t : ℝ) : charFun ((jumpLaw mode r).map ((↑) : ℤ → ℝ)) t = (jumpFactor mode r t : ℂ) := by
  let z := Complex.exp (t * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hzi : ‖z⁻¹‖ = 1 := by simp [hz]
  let f (j : ℤ) := (jumpMass mode r j : ℂ) * z^j
  have hp : HasSum (fun n : ℕ ↦ f (n+1)) (oneSide mode r z) := by
    convert oneSide_sum mode hr h hz using 1
    ext n
    simp only [f, ← Nat.cast_succ, zpow_natCast]
    rw [Nat.cast_succ, mass_succ]
  have hn : HasSum (fun n : ℕ ↦ f (-(n+1))) (oneSide mode r z⁻¹) := by
    convert oneSide_sum mode hr h hzi using 1
    ext n
    simp only [f, jumpMass_neg, ← Nat.cast_succ, zpow_neg, zpow_natCast, inv_pow]
    rw [Nat.cast_succ, mass_succ]
  rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop),
    jump_integral mode hr h]
  have he (j : ℤ) : (jumpMass mode r j) • Complex.exp (t * ((j : ℝ) : ℂ) * Complex.I) = f j := by
    dsimp [f, z]
    rw [← Complex.exp_int_mul]
    congr 2
    ring
  simp_rw [he]
  rw [(hp.of_add_one_of_neg_add_one hn).tsum_eq]
  have h0 : f 0 = 1 - 2*(r : ℂ) := by simp [f, jumpMass]
  rw [h0]
  have hzcos : z + z⁻¹ = 2*(Real.cos t : ℂ) := by
    dsimp [z]
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    simp
    ring
  have hzprod : z*z⁻¹ = 1 := mul_inv_cancel₀ (Complex.exp_ne_zero _)
  push_cast at hzcos
  cases mode
  · have nz (v : ℂ) (hv : ‖v‖ = 1) : 1 - r*v ≠ 0 := by
      intro hq
      have hvr := congrArg norm (sub_eq_zero.mp hq)
      rw [norm_one, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at hvr
      linarith
    have hden : (1-(r : ℂ)*z)*(1-r*z⁻¹) = (1-r)^2 + 2*r*(1-(Real.cos t : ℂ)) := by
      push_cast
      linear_combination (r : ℂ)^2 * hzprod - (r : ℂ) * hzcos
    dsimp [oneSide, jumpFactor]
    push_cast
    push_cast at hden
    rw [← hden]
    generalize hv : z⁻¹ = v at *
    field_simp [nz z hz, nz v hzi]
    linear_combination (r : ℂ)*(1+r) * hzcos - (2*(r : ℂ)^2) * hzprod
  · dsimp [oneSide, jumpFactor]; push_cast
    linear_combination (r : ℂ) * hzcos

end AllScalesEPSElliott

-- ===== Vendored from Conjectures.Goldbach.Ogp00ApDistinct.FourierCutoffAndPoisson =====

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/LowFrequency/FourierCutoffAndPoisson.lean to the community modules.


open MeasureTheory Complex
open scoped SchwartzMap FourierTransform

namespace AllScalesEPSElliott

/-- The Fourier transform with angular frequency and negative exponential. -/
noncomputable def angularFourier (η : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, η t * Complex.exp (↑(-(u * t)) * I)

private theorem integral_dilate (η : ℝ → ℂ) (s : ℝ) {R : ℝ} (hR : R ≠ 0) :
    (∫ a : ℝ, η (R * a) * Complex.exp (↑(-(s * a)) * I)) =
      (↑|R⁻¹| : ℂ) * angularFourier η (s / R) := by
  have h (a : ℝ) : s / R * (R * a) = s * a := by field_simp
  simpa only [angularFourier, h, Complex.real_smul, smul_eq_mul] using
    (Measure.integral_comp_mul_left
      (fun t : ℝ => η t * Complex.exp (↑(-(s / R * t)) * I)) R)

/-- Dilation of an even cutoff gives the reciprocal Jacobian in Fourier inversion. -/
theorem fourier_cutoff_integral (η : ℝ → ℂ) (heven : Function.Even η)
    {R : ℝ} (hR : 0 < R) (m : ℤ) :
    (∫ a : ℝ, η (R * a) * Complex.exp (↑(2 * Real.pi * m * a) * I)) =
      (1 / (R : ℂ)) * angularFourier η (2 * Real.pi * m / R) := by
  have h := integral_dilate η (-(2 * Real.pi * m)) (R := -R) (neg_ne_zero.mpr hR.ne')
  change ∀ t, η (-t) = η t at heven
  simpa only [neg_mul, heven, neg_neg, neg_div_neg_eq, inv_neg, abs_neg,
    abs_of_pos (inv_pos.mpr hR), Complex.ofReal_inv, one_div] using h

/-- Poisson summation for a smooth cutoff supported on the interval of radius two. -/
theorem fourier_cutoff_poisson (η : 𝓢(ℝ, ℂ)) (hzero : η 0 = 1)
    (hsupp : ∀ t : ℝ, 2 < |t| → η t = 0) {R : ℝ} (hR : 2 < R) :
    (∑' m : ℤ, (1 / (R : ℂ)) * angularFourier η (2 * Real.pi * m / R)) = 1 := by
  have hpos : 0 < R := lt_trans zero_lt_two hR
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 R hpos.ne')
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e η
  have hf (t : ℝ) : f t = η (R * t) := by
    change η (t * R) = η (R * t)
    rw [mul_comm]
  have hF (m : ℤ) : (𝓕 f) (m : ℝ) =
      (1 / (R : ℂ)) * angularFourier η (2 * Real.pi * m / R) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    convert integral_dilate η (2 * Real.pi * m) hpos.ne' using 1
    · apply integral_congr_ae
      filter_upwards with t
      rw [hf, smul_eq_mul, mul_comm]
      congr 3
      push_cast
      ring
    · rw [abs_of_pos (inv_pos.mpr hpos), Complex.ofReal_inv, one_div]
  have hsum := f.tsum_eq_tsum_fourier 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, hF, hf] at hsum
  rw [← hsum, tsum_eq_single 0]
  · simpa using hzero
  · intro n hn
    apply hsupp
    rw [abs_mul, abs_of_pos hpos]
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |n| by have := abs_pos.mpr hn; omega)
    exact hR.trans_le (le_mul_of_one_le_right hpos.le hn')

/-- A perturbation of size at most one keeps the full polynomial decay of
the derivative in a mean-value estimate for a Schwartz function. -/
theorem schwartz_shift_bound (F : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, |h| ≤ 1 →
      ‖F (x + h) - F x‖ ≤ C / (1 + |x|) ^ k * |h| := by
  let D := SchwartzMap.derivCLM ℝ ℂ F
  let B := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) D
  have hB (z : ℝ) : (1 + |z|) ^ k * ‖deriv F z‖ ≤ B := by
    simpa [B, D, Real.norm_eq_abs, SchwartzMap.derivCLM_apply] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl D z
  have hB0 : 0 ≤ B := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hB 0)
  refine ⟨2 ^ k * B, by positivity, fun x h hh ↦ ?_⟩
  have bound (z : ℝ) (hz : z ∈ Metric.closedBall x 1) :
      ‖deriv F z‖ ≤ 2 ^ k * B / (1 + |x|) ^ k := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hz
    have htri := abs_sub_le x z 0
    rw [sub_zero, sub_zero, abs_sub_comm x z] at htri
    have hx : 1 + |x| ≤ 2 * (1 + |z|) := by linarith [abs_nonneg z]
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc
      _ ≤ (2 * (1 + |z|)) ^ k * ‖deriv F z‖ := by gcongr
      _ = 2 ^ k * ((1 + |z|) ^ k * ‖deriv F z‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact hB z
  have hM := (convex_closedBall x (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (F.hasDerivAt z).differentiableAt) bound
    (Metric.mem_closedBall_self zero_le_one)
    (show x + h ∈ Metric.closedBall x 1 by simpa [Metric.mem_closedBall, Real.dist_eq] using hh)
  simpa [Real.norm_eq_abs] using hM

private theorem angular_schwartz (η : 𝓢(ℝ, ℂ)) :
    ∃ F : 𝓢(ℝ, ℂ), ∀ t : ℝ, F t = angularFourier η t := by
  let c := (2 * Real.pi)⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (𝓕 η), fun t ↦ ?_⟩
  change (𝓕 η) (t * c) = angularFourier η t
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, angularFourier]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, mul_comm]
  congr 3
  dsimp [c]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem rough_factorization (z n : ℕ) (hn : n ≠ 0) :
    (roughPart z n).factorization = n.factorization.filter (z < ·) := by
  let g := n.factorization.filter (z < ·)
  have h₁ : smoothPart z n = (n.factorization.filter (· ≤ z)).prod (· ^ ·) := by
    rw [Finsupp.prod_filter_index]; rfl
  have hm : smoothPart z n * g.prod (· ^ ·) = n := by
    rw [h₁]
    simpa only [g, ← not_le, Finsupp.prod_filter_mul_prod_filter_not] using
      (Nat.prod_factorization_pow_eq_self hn)
  have hp : 0 < smoothPart z n := by
    by_contra! h
    have h' : smoothPart z n = 0 := by omega
    simp [h'] at hm
    exact hn hm.symm
  have hr : roughPart z n = g.prod (· ^ ·) := by
    unfold roughPart
    calc
      _ = (smoothPart z n * g.prod (· ^ ·)) / smoothPart z n := congrArg (· / smoothPart z n) hm.symm
      _ = _ := Nat.mul_div_cancel_left _ hp
  rw [hr, Nat.factorization_prod_pow_eq_self]
  intro p h
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1

/-- Number of prime factors with multiplicity in the interval (w,z]. -/
def bigOmegaBand (w z n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (fun p ↦ w < p ∧ p ≤ z), n.factorization p

private theorem above_eq_sum (z n : ℕ) (hn : n ≠ 0) :
    bigOmegaAbove z n = ∑ p ∈ n.primeFactors.filter (z < ·), n.factorization p := by
  rw [bigOmegaAbove, bigOmega, ArithmeticFunction.cardFactors_eq_sum_factorization,
    rough_factorization z n hn, Finsupp.sum_filter_index]
  rfl

theorem bigOmegaAbove_band_add {w z n : ℕ} (hwz : w ≤ z) (hn : n ≠ 0) :
    bigOmegaAbove w n = bigOmegaBand w z n + bigOmegaAbove z n := by
  rw [above_eq_sum w n hn, above_eq_sum z n hn, bigOmegaBand]
  have h := Finset.sum_filter_add_sum_filter_not (n.primeFactors.filter (w < ·))
    (· ≤ z) n.factorization
  simpa only [Finset.filter_filter, not_le, and_iff_right_of_imp (fun h ↦ lt_of_le_of_lt hwz h)]
    using h.symm

/-- Each prime counted in the upper tail contributes at least log z to log n. -/
theorem bigOmegaAbove_log_bound {z n : ℕ} (hz : 1 < z) (hn : n ≠ 0) :
    (bigOmegaAbove z n : ℝ) ≤ Real.log n / Real.log z := by
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast hz))]
  have hzpow : z ^ bigOmegaAbove z n ≤ n := by
    rw [above_eq_sum z n hn, ← Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ p ∈ n.primeFactors.filter (z < ·), p ^ n.factorization p :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.le _
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset ..)
        (fun _ _ ↦ Nat.zero_le _) (fun p hp _ ↦ Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  have hlog := Real.log_le_log (by positivity : 0 < (z : ℝ) ^ bigOmegaAbove z n)
    (by exact_mod_cast hzpow : (z : ℝ) ^ bigOmegaAbove z n ≤ n)
  rwa [Real.log_pow] at hlog

/-- Pointwise Schwartz error when the phase difference at consecutive integers
retains only primes between the cutoffs. The estimate is uniform in the target m. -/
theorem fourier_cutoff_band_error (η : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w z n : ℕ}, w ≤ z → 1 < z → 0 < n →
      ∀ {R : ℝ}, 0 < R → ∀ m : ℤ,
      let s := 2 * Real.pi / R
      let band := s * ((bigOmegaBand w z (n + 1) : ℝ) - bigOmegaBand w z n - m)
      let full := s * ((bigOmegaAbove w (n + 1) : ℝ) - bigOmegaAbove w n - m)
      let E := s * (Real.log (n + 1) / Real.log z)
      E ≤ 1 → ‖angularFourier η full - angularFourier η band‖ ≤ C / (1 + |band|) ^ k * E := by
  obtain ⟨F, hF⟩ := angular_schwartz η
  obtain ⟨C, hC, hshift⟩ := schwartz_shift_bound F k
  refine ⟨C, hC, ?_⟩
  intro w z n hwz hz hn R hR m s band full E hE
  let d := (bigOmegaAbove z (n + 1) : ℝ) - bigOmegaAbove z n
  have hpos : 0 ≤ s := by dsimp [s]; positivity
  have hfull : full = band + s * d := by
    dsimp [full, band, d]
    rw [bigOmegaAbove_band_add hwz (Nat.succ_ne_zero n), bigOmegaAbove_band_add hwz hn.ne']
    push_cast
    ring
  have ht : |d| ≤ Real.log (n + 1) / Real.log z := by
    have h₀ := bigOmegaAbove_log_bound hz hn.ne'
    have h₁ := bigOmegaAbove_log_bound hz (Nat.succ_ne_zero n)
    push_cast at h₁
    have hmono : Real.log n / Real.log z ≤ Real.log (n + 1) / Real.log z :=
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hn) (by linarith))
        (Real.log_pos (by exact_mod_cast hz)).le
    have h₀' := h₀.trans hmono
    rw [abs_le]
    dsimp [d]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z n),
      Nat.cast_nonneg (α := ℝ) (bigOmegaAbove z (n+1))]
  have hd : |s * d| ≤ E := by rw [abs_mul, abs_of_nonneg hpos]; exact mul_le_mul_of_nonneg_left ht hpos
  rw [hfull, ← hF, ← hF]
  exact (hshift band (s * d) (hd.trans hE)).trans (mul_le_mul_of_nonneg_left hd (by positivity))

/-- Continuous Gaussian kernel in the lattice local limit formula. -/
theorem llt_gaussian_integral (y : ℝ) :
    (∫ x : ℝ, Complex.exp (-(4 * (Real.pi : ℂ) ^ 2) * x ^ 2 -
      2 * Real.pi * I * y * x)) =
      ↑(1 / (2 * Real.sqrt Real.pi)) * Complex.exp (-(y : ℂ) ^ 2 / 4) := by
  let b : ℝ := 4 * Real.pi ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hroot : Real.sqrt (Real.pi / b) = 1 / (2 * Real.sqrt Real.pi) := by
    have hb' : Real.pi / b = (4 * Real.pi)⁻¹ := by
      dsimp [b]
      field_simp [Real.pi_ne_zero]
    rw [hb', Real.sqrt_inv, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    rw [one_div]
  have hcoef : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
      ↑(1 / (2 * Real.sqrt Real.pi)) := by
    rw [← hroot, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), Complex.ofReal_div]
    norm_num
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by exact hb) (-2 * Real.pi * y)
  rw [hcoef] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with x
    rw [← Complex.exp_add]
    congr 1
    dsimp [b]
    push_cast
    ring
  · congr 2
    dsimp [b]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring

end AllScalesEPSElliott
