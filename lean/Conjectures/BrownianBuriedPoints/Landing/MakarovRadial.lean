import Conjectures.BrownianBuriedPoints.Landing.MakarovMGF
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
-- SPDX-License-Identifier: Apache-2.0

namespace Conjectures.BrownianBuriedPoints.LandingMakarovMGF

open Complex Set Topology Filter Metric MeasureTheory intervalIntegral
open Conjectures.BrownianBuriedPoints.LandingCauchyHomology
open Conjectures.BrownianBuriedPoints.LandingRiemannMap
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open scoped ENNReal Real

noncomputable section

/-! ### 3. Dyadic Borel-Cantelli and Makarov radial limits -/

/-- Dyadic radii `dyadR k = (1 - 2^{-k}) / (1 + 2^{-k})` corresponding to Cayley height `2^{-k}`! -/
def dyadR (k : ℕ) : ℝ := (1 - (2 : ℝ)⁻¹ ^ k) / (1 + (2 : ℝ)⁻¹ ^ k)

lemma dyadR_nonneg (k : ℕ) : 0 ≤ dyadR k := by
  unfold dyadR
  have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  exact div_nonneg (by linarith) (by positivity)

lemma dyadR_lt_one (k : ℕ) : dyadR k < 1 := by
  unfold dyadR
  rw [div_lt_one (by positivity)]
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  linarith

lemma dyadR_strictMono : StrictMono dyadR := by
  intro m k hmk
  unfold dyadR
  have hlt : (2 : ℝ)⁻¹ ^ k < (2 : ℝ)⁻¹ ^ m :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmk
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma one_sub_dyadR_ratio {m k : ℕ} (hmk : m < k) :
    (1 - dyadR m) / (1 - dyadR k) ≤ 2 * (2 : ℝ) ^ (k - m) := by
  have hform : ∀ j : ℕ, 1 - dyadR j = 2 * (2 : ℝ)⁻¹ ^ j / (1 + (2 : ℝ)⁻¹ ^ j) := fun j => by
    unfold dyadR; field_simp [(show (1 : ℝ) + (2 : ℝ)⁻¹ ^ j ≠ 0 by positivity)]; ring
  rw [hform m, hform k]
  have h1m : (1 : ℝ) ≤ 1 + (2 : ℝ)⁻¹ ^ m := by linarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) m]
  have h1k : 1 + (2 : ℝ)⁻¹ ^ k ≤ 2 := by
    have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num); linarith
  have hpow : (2 : ℝ)⁻¹ ^ m / (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (k - m) := by
    rw [inv_pow, inv_pow]; field_simp [(show (2 : ℝ) ^ m ≠ 0 by positivity), (show (2 : ℝ) ^ k ≠ 0 by positivity)]; rw [← pow_add, Nat.add_sub_of_le hmk.le]
  have hrew : 2 * (2 : ℝ)⁻¹ ^ m / (1 + (2 : ℝ)⁻¹ ^ m) / (2 * (2 : ℝ)⁻¹ ^ k / (1 + (2 : ℝ)⁻¹ ^ k)) =
      ((1 + (2 : ℝ)⁻¹ ^ k) / (1 + (2 : ℝ)⁻¹ ^ m)) * ((2 : ℝ)⁻¹ ^ m / (2 : ℝ)⁻¹ ^ k) := by
    field_simp [(show (1 : ℝ) + (2 : ℝ)⁻¹ ^ m ≠ 0 by positivity),
      (show (1 : ℝ) + (2 : ℝ)⁻¹ ^ k ≠ 0 by positivity),
      (show (2 : ℝ)⁻¹ ^ k ≠ 0 by positivity)]
  rw [hrew, hpow]
  have hfrac : (1 + (2 : ℝ)⁻¹ ^ k) / (1 + (2 : ℝ)⁻¹ ^ m) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right hfrac (by positivity)

/-- Angle `θ` satisfies Makarov's dyadic log-derivative distortion bound starting at scale `K`. -/
def MakarovGoodAt (φ : ℂ → ℂ) (K : ℕ) (θ : ℝ) : Prop :=
  ∀ k ≥ K, ∀ m < k,
    |Real.log (‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ /
      ‖deriv φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ))‖)| ≤
      200 * Real.sqrt (((k - m + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2))

/-- Canonical radial limit `lim_{r → 1⁻} φ(r e^{iθ})`. -/
def radialLimit (φ : ℂ → ℂ) (θ : ℝ) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ => φ ((r : ℂ) * Complex.exp (Complex.I * θ)))

lemma isClosed_makarovGoodAt {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) (K : ℕ) :
    IsClosed {θ : ℝ | MakarovGoodAt φ K θ} := by
  have heq : {θ : ℝ | MakarovGoodAt φ K θ} =
      ⋂ k : ℕ, ⋂ (_ : k ≥ K), ⋂ m : ℕ, ⋂ (_ : m < k),
        {θ : ℝ | |Real.log (‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ /
          ‖deriv φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ))‖)| ≤
          200 * Real.sqrt (((k - m + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2))} := by
    ext θ; simp [MakarovGoodAt]
  rw [heq]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun m => isClosed_iInter fun _ => ?_
  have hc : ∀ j : ℕ, Continuous (fun θ : ℝ => ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * θ))‖) := fun j =>
    ((hφ.deriv Metric.isOpen_ball).continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      fun θ => by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (dyadR_nonneg j), mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact dyadR_lt_one j).norm
  have hne : ∀ j : ℕ, ∀ θ : ℝ, ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * θ))‖ ≠ 0 := fun j θ =>
    norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (dyadR_nonneg j), mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact dyadR_lt_one j))
  exact isClosed_le (((hc k).div (hc m) (hne m)).log (fun θ => div_ne_zero (hne k θ) (hne m θ))).abs continuous_const

/-- Almost every `θ ∈ [0, 2π)` satisfies `MakarovGoodAt φ K θ` for some `K : ℕ`. -/
theorem ae_exists_makarovGoodAt {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))), ∃ K : ℕ, MakarovGoodAt φ K θ := by
  let ν := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))
  let BadPair : ℕ → ℕ → Set ℝ := fun k m =>
    {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      200 * Real.sqrt (((k - m + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2)) <
        |Real.log (‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ /
          ‖deriv φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ))‖)|}
  let Bad : ℕ → Set ℝ := fun k => ⋃ m ∈ Finset.range k, BadPair k m
  have hBadPair_le : ∀ k m : ℕ, m < k → ν (BadPair k m) ≤ ENNReal.ofReal (4 * Real.pi / ((k : ℝ) + 2) ^ 4) := by
    intro k m hmk
    set d : ℝ := ((k - m + 1 : ℕ) : ℝ)
    have hd_pos : 0 < d := by dsimp [d]; positivity
    have hk2_gt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlogk_pos : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos hk2_gt1
    set T : ℝ := 200 * Real.sqrt (d * Real.log ((k : ℝ) + 2))
    have hT_pos : 0 < T := by positivity
    have hlog_ratio : 1 + Real.log ((1 - dyadR m) / (1 - dyadR k)) ≤ 2 * d := by
      have h1 := one_sub_dyadR_ratio hmk
      have h2 : Real.log ((1 - dyadR m) / (1 - dyadR k)) ≤ Real.log (2 * (2 : ℝ) ^ (k - m)) :=
        Real.log_le_log (div_pos (sub_pos.mpr (dyadR_lt_one m)) (sub_pos.mpr (dyadR_lt_one k))) h1
      have h3 : Real.log (2 * (2 : ℝ) ^ (k - m)) = ((k - m + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast [Nat.cast_sub hmk.le]; ring
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hd_ge1 : 1 ≤ d := by dsimp [d]; exact_mod_cast (by omega : 1 ≤ k - m + 1)
      nlinarith
    -- Pick `α = √(log (k + 2) / (600 * d))`:
    -- `1200 * α² * (2 * d) = 4 * log (k + 2)` and `α * T = (200 / √600) * log (k + 2) > 8 * log (k + 2)`
    -- (since `200² = 40000 > 38400 = 64 * 600`!!), so `α * T - 4 * log (k + 2) > 4 * log (k + 2)`!
    set α : ℝ := Real.sqrt (Real.log ((k : ℝ) + 2) / (600 * d))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hα_sq : α ^ 2 = Real.log ((k : ℝ) + 2) / (600 * d) := Real.sq_sqrt (by positivity)
    have hαT_ge : 8 * Real.log ((k : ℝ) + 2) ≤ α * T := by
      have hsq : (8 * Real.log ((k : ℝ) + 2)) ^ 2 ≤ (α * T) ^ 2 := by
        rw [mul_pow, mul_pow, hα_sq]
        have hTsq : T ^ 2 = 40000 * (d * Real.log ((k : ℝ) + 2)) := by
          dsimp [T]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        rw [hTsq]
        have hrew : Real.log ((k : ℝ) + 2) / (600 * d) * (40000 * (d * Real.log ((k : ℝ) + 2))) =
            (200 / 3) * Real.log ((k : ℝ) + 2) ^ 2 := by
          field_simp [hd_pos.ne']; ring
        rw [hrew]; nlinarith [sq_nonneg (Real.log ((k : ℝ) + 2))]
      nlinarith [mul_nonneg hα_pos.le hT_pos.le]
    let Xlog : ℝ → ℝ := fun θ =>
      Real.log (‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ /
        ‖deriv φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ))‖)
    have hXlog_cont : Continuous Xlog := by
      have hc : ∀ j : ℕ, Continuous (fun θ : ℝ => ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * θ))‖) := fun j =>
        ((hφ.deriv Metric.isOpen_ball).continuousOn.comp_continuous
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
          fun θ => by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (dyadR_nonneg j), mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
            exact dyadR_lt_one j).norm
      have hne : ∀ j : ℕ, ∀ θ : ℝ, ‖deriv φ ((dyadR j : ℂ) * Complex.exp (Complex.I * θ))‖ ≠ 0 := fun j θ =>
        norm_ne_zero_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hinj (by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (dyadR_nonneg j), mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact dyadR_lt_one j))
      exact ((hc k).div (hc m) (hne m)).log fun θ => div_ne_zero (hne k θ) (hne m θ)
    have hmgf_bound : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((sgn * α) * Xlog θ)) ≤
          (2 * Real.pi) * Real.exp (4 * Real.log ((k : ℝ) + 2)) := by
      intro sgn hsgn
      have hsgn_sq : (sgn * α) ^ 2 = α ^ 2 := by rcases hsgn with rfl | rfl <;> ring
      have h1 := makarov_mgf_bound hφ hinj (dyadR_nonneg m) (dyadR_strictMono hmk) (dyadR_lt_one k) (sgn * α)
      have h2 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((sgn * α) * Xlog θ) ≤
          Real.exp (4 * Real.log ((k : ℝ) + 2)) := by
        calc _ ≤ Real.exp (1200 * (sgn * α) ^ 2 * (1 + Real.log ((1 - dyadR m) / (1 - dyadR k)))) := h1
          _ ≤ Real.exp (1200 * α ^ 2 * (2 * d)) := by
              rw [hsgn_sq]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_ratio (by positivity))
          _ = Real.exp (4 * Real.log ((k : ℝ) + 2)) := by
              rw [hα_sq]; congr 1; field_simp [hd_pos.ne']; ring
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have := mul_le_mul_of_nonneg_left h2 h2pi_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at this
    -- Markov inequality: `exp(α * T) * (ν (BadPair k m)).toReal ≤ ∫₀^{2π} (exp(α Xlog) + exp(-α Xlog))`
    have hBad_meas : MeasurableSet (BadPair k m) :=
      measurableSet_Ico.inter (measurableSet_lt measurable_const hXlog_cont.abs.measurable)
    have hmarkov : Real.exp (α * T) * (ν (BadPair k m)).toReal ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((1 * α) * Xlog θ)) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp ((-1 * α) * Xlog θ)) := by
      have hIco_eq : ∀ f : ℝ → ℝ, Continuous f →
          (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = ∫ θ, f θ ∂ν := fun f hf => by
        rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Ico_eq_integral_Ioo]
      rw [hIco_eq (fun θ => Real.exp ((1 * α) * Xlog θ)) (Real.continuous_exp.comp (continuous_const.mul hXlog_cont)),
        hIco_eq (fun θ => Real.exp ((-1 * α) * Xlog θ)) (Real.continuous_exp.comp (continuous_const.mul hXlog_cont))]
      have hint1 : Integrable (fun θ => Real.exp ((1 * α) * Xlog θ)) ν :=
        (Real.continuous_exp.comp (continuous_const.mul hXlog_cont)).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ico_subset_Icc_self
      have hint2 : Integrable (fun θ => Real.exp ((-1 * α) * Xlog θ)) ν :=
        (Real.continuous_exp.comp (continuous_const.mul hXlog_cont)).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ico_subset_Icc_self
      rw [← integral_add hint1 hint2]
      have hset_le : ∫ θ in BadPair k m, Real.exp (α * T) ∂ν ≤
          ∫ θ, (Real.exp ((1 * α) * Xlog θ) + Real.exp ((-1 * α) * Xlog θ)) ∂ν := by
        calc ∫ θ in BadPair k m, Real.exp (α * T) ∂ν
            ≤ ∫ θ in BadPair k m, (Real.exp ((1 * α) * Xlog θ) + Real.exp ((-1 * α) * Xlog θ)) ∂ν := by
              refine setIntegral_mono_on (integrableOn_const (hs := by
                have hfin : ν (BadPair k m) ≤ ν (Set.Ico 0 (2 * Real.pi)) := measure_mono (fun _ h => h.1)
                have hvol : ν (Set.Ico 0 (2 * Real.pi)) < ⊤ := by
                  simp only [ν, Measure.restrict_apply_self, Real.volume_Ico, sub_zero]
                  exact ENNReal.ofReal_lt_top
                exact (hfin.trans_lt hvol).ne))
                ((hint1.add hint2).integrableOn) hBad_meas fun θ hθ => ?_
              have hlt : T < |Xlog θ| := hθ.2
              rcases le_or_gt 0 (Xlog θ) with hpos | hneg
              · rw [abs_of_nonneg hpos] at hlt
                have h1 : Real.exp (α * T) ≤ Real.exp ((1 * α) * Xlog θ) := by
                  rw [one_mul]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hα_pos.le)
                linarith [Real.exp_pos ((-1 * α) * Xlog θ)]
              · rw [abs_of_neg hneg] at hlt
                have h1 : Real.exp (α * T) ≤ Real.exp ((-1 * α) * Xlog θ) := by
                  have : (-1 * α) * Xlog θ = α * (-Xlog θ) := by ring
                  rw [this]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hα_pos.le)
                linarith [Real.exp_pos ((1 * α) * Xlog θ)]
          _ ≤ ∫ θ, (Real.exp ((1 * α) * Xlog θ) + Real.exp ((-1 * α) * Xlog θ)) ∂ν :=
              setIntegral_le_integral (hint1.add hint2)
                (Filter.Eventually.of_forall fun θ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] at hset_le
      exact hset_le
    have hsum_bd : Real.exp (α * T) * (ν (BadPair k m)).toReal ≤
        4 * Real.pi * Real.exp (4 * Real.log ((k : ℝ) + 2)) := by
      have h1 := hmgf_bound 1 (Or.inl rfl)
      have h2 := hmgf_bound (-1) (Or.inr rfl)
      linarith
    have hreal_le : (ν (BadPair k m)).toReal ≤ 4 * Real.pi / ((k : ℝ) + 2) ^ 4 := by
      have hexp_ge : Real.exp (8 * Real.log ((k : ℝ) + 2)) ≤ Real.exp (α * T) :=
        Real.exp_le_exp.mpr hαT_ge
      have hpow4 : Real.exp (4 * Real.log ((k : ℝ) + 2)) = ((k : ℝ) + 2) ^ 4 := by
        rw [show (4 : ℝ) * Real.log ((k : ℝ) + 2) = ((4 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2) by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]
      have hpow8 : Real.exp (8 * Real.log ((k : ℝ) + 2)) = ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 2) ^ 4 := by
        rw [show (8 : ℝ) * Real.log ((k : ℝ) + 2) = 4 * Real.log ((k : ℝ) + 2) + 4 * Real.log ((k : ℝ) + 2) by ring,
          Real.exp_add, hpow4]
      rw [hpow4] at hsum_bd
      have hmul : ((k : ℝ) + 2) ^ 4 * ((k : ℝ) + 2) ^ 4 * (ν (BadPair k m)).toReal ≤
          4 * Real.pi * ((k : ℝ) + 2) ^ 4 := by
        calc _ = Real.exp (8 * Real.log ((k : ℝ) + 2)) * (ν (BadPair k m)).toReal := by rw [hpow8]
          _ ≤ Real.exp (α * T) * (ν (BadPair k m)).toReal :=
              mul_le_mul_of_nonneg_right hexp_ge ENNReal.toReal_nonneg
          _ ≤ 4 * Real.pi * ((k : ℝ) + 2) ^ 4 := hsum_bd
      have hpos4 : (0 : ℝ) < ((k : ℝ) + 2) ^ 4 := by positivity
      rw [le_div_iff₀ hpos4]
      nlinarith
    have hne_top : ν (BadPair k m) ≠ ⊤ := by
      have hfin : ν (BadPair k m) ≤ ν (Set.Ico 0 (2 * Real.pi)) := measure_mono (fun _ h => h.1)
      have hvol : ν (Set.Ico 0 (2 * Real.pi)) < ⊤ := by
        simp only [ν, Measure.restrict_apply_self, Real.volume_Ico, sub_zero]
        exact ENNReal.ofReal_lt_top
      exact (hfin.trans_lt hvol).ne
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_le_ofReal hreal_le
  -- Step 2: Summability of `ν (Bad k)` and Borel-Cantelli!
  have hBad_le : ∀ k : ℕ, ν (Bad k) ≤ ENNReal.ofReal (4 * Real.pi / ((k : ℝ) + 2) ^ 3) := by
    intro k
    calc ν (Bad k) ≤ ∑ m ∈ Finset.range k, ν (BadPair k m) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _m ∈ Finset.range k, ENNReal.ofReal (4 * Real.pi / ((k : ℝ) + 2) ^ 4) :=
          Finset.sum_le_sum fun m hm => hBadPair_le k m (Finset.mem_range.mp hm)
      _ = (k : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi / ((k : ℝ) + 2) ^ 4) := by simp
      _ = ENNReal.ofReal ((k : ℝ) * (4 * Real.pi / ((k : ℝ) + 2) ^ 4)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      _ ≤ ENNReal.ofReal (4 * Real.pi / ((k : ℝ) + 2) ^ 3) := by
          apply ENNReal.ofReal_le_ofReal
          have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hle : (k : ℝ) ≤ (k : ℝ) + 2 := by linarith
          calc (k : ℝ) * (4 * Real.pi / ((k : ℝ) + 2) ^ 4)
              ≤ ((k : ℝ) + 2) * (4 * Real.pi / ((k : ℝ) + 2) ^ 4) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = 4 * Real.pi / ((k : ℝ) + 2) ^ 3 := by field_simp [hpos.ne']
  have htsum_ne_top : (∑' k : ℕ, ν (Bad k)) ≠ ⊤ := by
    have hsum_real : Summable (fun k : ℕ => 4 * Real.pi / ((k : ℝ) + 2) ^ 3) := by
      have htele : Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
        refine summable_of_sum_range_le (c := 1) (fun _ => by positivity) fun N => ?_
        have hsum_eq : ∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
          induction N with
          | zero => simp
          | succ n ihn =>
            rw [Finset.sum_range_succ, ihn]; push_cast
            have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
            field_simp [h1, h2]; ring
        rw [hsum_eq]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (htele.mul_left (4 * Real.pi))
      have h1_le : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 3 := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        calc ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2) := by nlinarith
          _ ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2) * ((k : ℝ) + 2) := by nlinarith
          _ = ((k : ℝ) + 2) ^ 3 := by ring
      calc 4 * Real.pi / ((k : ℝ) + 2) ^ 3 = 4 * Real.pi * (1 / ((k : ℝ) + 2) ^ 3) := by ring
        _ ≤ 4 * Real.pi * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h1_le) (by positivity)
    have hle : (∑' k : ℕ, ν (Bad k)) ≤ ∑' k : ℕ, ENNReal.ofReal (4 * Real.pi / ((k : ℝ) + 2) ^ 3) :=
      tsum_le_tsum hBad_le
    have hfin : (∑' k : ℕ, ENNReal.ofReal (4 * Real.pi / ((k : ℝ) + 2) ^ 3)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    exact (hle.trans_lt hfin).ne
  have hae_bc := MeasureTheory.ae_eventually_notMem htsum_ne_top
  -- Step 3: For every `θ ∈ [0, 2π)` satisfying the Makarov bound, prove radial limit exists and lies in `frontier U`!
  have hae_Ico : ∀ᵐ θ ∂ν, θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
    ae_restrict_mem measurableSet_Ico
  filter_upwards [hae_bc, hae_Ico] with θ hθ_bc hθ_Ico
  rw [Filter.eventually_atTop] at hθ_bc
  rcases hθ_bc with ⟨K₀, hK₀⟩
  have hmak : ∀ k ≥ K₀, ∀ m < k,
      |Real.log (‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ /
        ‖deriv φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ))‖)| ≤
        200 * Real.sqrt (((k - m + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2)) := by
    intro k hk m hmk
    have hnot : θ ∉ Bad k := hK₀ k hk
    by_contra hgt; push Not at hgt
    exact hnot (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmk, hθ_Ico, hgt⟩)
  refine ⟨K₀, hmak⟩

/-- Every `θ` satisfying `MakarovGoodAt φ K₀ θ` has a radial limit `radialLimit φ θ ∈ frontier U`
with a uniform Cauchy tail rate depending only on `K₀` and `‖deriv φ 0‖`. -/
theorem makarovGoodAt_tendsto_radialLimit {U : Set ℂ} (hU_open : IsOpen U)
    {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ U)
    (hbij : Set.BijOn φ (Metric.ball 0 1) U)
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w)
    {K₀ : ℕ} {θ : ℝ} (hmak : MakarovGoodAt φ K₀ θ) :
    Tendsto (fun r : ℝ => φ ((r : ℂ) * Complex.exp (Complex.I * θ))) (𝓝[<] 1) (𝓝 (radialLimit φ θ)) ∧
    radialLimit φ θ ∈ frontier U ∧
    ∀ N ≥ max (K₀ + 1) 1000000000000,
      ‖radialLimit φ θ - φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        4 * (Real.exp 24 * ‖deriv φ 0‖ * 2) * (2 : ℝ)⁻¹ ^ (N / 2) := by
  -- Radial limit existence: bound `‖φ'(r e^{iθ})‖` on `[dyadR k, dyadR (k + 1)]` via Bloch bound!
  obtain ⟨g, hg_diff, _, hg_re, hg_bloch, _⟩ := exists_log_deriv_bloch hφ hbij.injOn
  have hstep_deriv : ∀ k : ℕ, ∀ r ∈ Set.Icc (dyadR k) (dyadR (k + 1)),
      ‖deriv φ ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        Real.exp 24 * ‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ := by
    intro k r hr
    set u : ℂ := Complex.exp (Complex.I * θ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h1mk1 : 0 < 1 - dyadR (k + 1) := sub_pos.mpr (dyadR_lt_one (k + 1))
    -- By MVT on `t ↦ g (t * u)` on `[dyadR k, r]`, `‖g (r * u) - g (dyadR k * u)‖ ≤ (6 / (1 - dyadR (k+1))) * (dyadR (k+1) - dyadR k) ≤ 24`!
    have hdg_bd : ∀ t ∈ Set.Icc (dyadR k) r,
        ‖deriv g ((t : ℂ) * u) * u‖ ≤ 6 / (1 - dyadR (k + 1)) := by
      intro t ht
      have ht_nn : 0 ≤ t := (dyadR_nonneg k).trans ht.1
      have ht_lt1 : t < 1 := (ht.2.trans hr.2).trans_lt (dyadR_lt_one (k + 1))
      have htu : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht_nn, hu_norm, mul_one]; exact ht_lt1
      rw [norm_mul, hu_norm, mul_one]
      have hbl := hg_bloch _ htu
      have hnt : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn, hu_norm, mul_one]
      rw [hnt] at hbl
      have h1mt : 1 - dyadR (k + 1) ≤ 1 - t ^ 2 := by nlinarith [ht_nn, ht_lt1, ht.2, hr.2]
      exact hbl.trans (div_le_div_of_nonneg_left (by norm_num) h1mk1 h1mt)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => g ((t : ℂ) * u)) (f' := fun t : ℝ => deriv g ((t : ℂ) * u) * u)
      (C := 6 / (1 - dyadR (k + 1))) (fun t ht => by
        have ht_nn : 0 ≤ t := (dyadR_nonneg k).trans ht.1
        have htu : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht_nn, hu_norm, mul_one]; exact (ht.2.trans hr.2).trans_lt (dyadR_lt_one (k + 1))
        have hd1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by simpa using Complex.ofRealCLM.hasDerivAt.mul_const u
        have hd2 := (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds htu)).hasDerivAt.scomp t hd1
        have hd3 : HasDerivAt (fun s : ℝ => g ((s : ℂ) * u)) (deriv g ((t : ℂ) * u) * u) t := by
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using hd2
        exact hd3.hasDerivWithinAt)
      hdg_bd (convex_Icc (dyadR k) r) ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at hmvt
    have hdiff_le : dyadR (k + 1) - dyadR k ≤ 4 * (1 - dyadR (k + 1)) := by
      have h1 : 1 - dyadR k ≤ 4 * (1 - dyadR (k + 1)) := by
        have hr_rat := one_sub_dyadR_ratio (Nat.lt_succ_self k)
        have hsub : k + 1 - k = 1 := by omega
        rw [hsub, pow_one] at hr_rat
        have h := (div_le_iff₀ h1mk1).mp hr_rat
        linarith
      linarith
    have h24 : 6 / (1 - dyadR (k + 1)) * (r - dyadR k) ≤ 24 := by
      calc 6 / (1 - dyadR (k + 1)) * (r - dyadR k)
          ≤ 6 / (1 - dyadR (k + 1)) * (4 * (1 - dyadR (k + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)
        _ = 24 := by field_simp [h1mk1.ne']; ring
    have hre_diff : (g ((r : ℂ) * u)).re - (g ((dyadR k : ℂ) * u)).re ≤ 24 := by
      calc (g ((r : ℂ) * u)).re - (g ((dyadR k : ℂ) * u)).re
          = (g ((r : ℂ) * u) - g ((dyadR k : ℂ) * u)).re := rfl
        _ ≤ ‖g ((r : ℂ) * u) - g ((dyadR k : ℂ) * u)‖ := Complex.re_le_norm _
        _ ≤ 24 := hmvt.trans h24
    have hru : (r : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((dyadR_nonneg k).trans hr.1), hu_norm, mul_one]
      exact hr.2.trans_lt (dyadR_lt_one (k + 1))
    have hku : (dyadR k : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (dyadR_nonneg k), hu_norm, mul_one]
      exact dyadR_lt_one k
    rw [hg_re _ hru, hg_re _ hku] at hre_diff
    have hpos_r : 0 < ‖deriv φ ((r : ℂ) * u)‖ :=
      norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hru)
    have hpos_k : 0 < ‖deriv φ ((dyadR k : ℂ) * u)‖ :=
      norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn hku)
    have hexp := Real.exp_le_exp.mpr (show Real.log ‖deriv φ ((r : ℂ) * u)‖ ≤ 24 + Real.log ‖deriv φ ((dyadR k : ℂ) * u)‖ by linarith)
    rwa [Real.exp_log hpos_r, Real.exp_add, Real.exp_log hpos_k] at hexp
  -- Bound the oscillation on `[dyadR k, dyadR (k + 1)]` by `C_θ * (2⁻¹) ^ (k / 2)` for `k ≥ K₁`!
  set K₁ : ℕ := max (K₀ + 1) 1000000000000
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1; linarith
  have hblock_decay : ∀ k ≥ K₁, ∀ r₁ ∈ Set.Icc (dyadR k) (dyadR (k + 1)), ∀ r₂ ∈ Set.Icc (dyadR k) (dyadR (k + 1)),
      ‖φ ((r₂ : ℂ) * Complex.exp (Complex.I * θ)) - φ ((r₁ : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        Real.exp 24 * ‖deriv φ 0‖ * 2 * (2 : ℝ)⁻¹ ^ (k / 2) := by
    intro k hk r₁ hr₁ r₂ hr₂
    have hk_K0 : K₀ ≤ k := by omega
    have hk_big : (10 ^ 12 : ℝ) ≤ (k : ℝ) := by
      have hnat : (1000000000000 : ℕ) ≤ k := (le_max_right (K₀ + 1) 1000000000000).trans hk
      have hreal : ((1000000000000 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnat
      norm_num at hreal ⊢; linarith
    have hk_pos : 0 < k := by omega
    have hm0 := hmak k hk_K0 0 hk_pos
    simp only [Nat.sub_zero, dyadR, pow_zero, sub_self, zero_div, Complex.ofReal_zero, zero_mul] at hm0
    have hlog_le : Real.log (‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ / ‖deriv φ 0‖) ≤
        200 * Real.sqrt (((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2)) :=
      (le_abs_self _).trans hm0
    -- Prove `200 * √((k + 1) * log (k + 2)) ≤ ((k - k / 2 : ℕ) : ℝ) * log 2`!
    set s : ℝ := Real.sqrt (Real.sqrt ((k : ℝ) + 2))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hs4 : s ^ 4 = (k : ℝ) + 2 := by
      dsimp only [s]
      have h1 : (Real.sqrt (Real.sqrt ((k : ℝ) + 2))) ^ 2 = Real.sqrt ((k : ℝ) + 2) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      calc (Real.sqrt (Real.sqrt ((k : ℝ) + 2))) ^ 4
          = ((Real.sqrt (Real.sqrt ((k : ℝ) + 2))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((k : ℝ) + 2)) ^ 2 := by rw [h1]
        _ = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hlogk_le : Real.log ((k : ℝ) + 2) ≤ 4 * s := by
      rw [← hs4, Real.log_pow]
      have h1 := Real.log_le_sub_one_of_pos hs_pos
      push_cast; linarith
    have hsqrt_le : 200 * Real.sqrt (((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2)) ≤
        ((k / 2 : ℕ) : ℝ) * Real.log 2 := by
      have hk2_ge : (k : ℝ) / 3 ≤ ((k / 2 : ℕ) : ℝ) := by
        have h1 : k ≤ 2 * (k / 2) + 1 := by omega
        have h2 : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hrhs_ge : (k : ℝ) / 6 ≤ ((k / 2 : ℕ) : ℝ) * Real.log 2 := by nlinarith
      suffices hsq : (200 * Real.sqrt (((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2))) ^ 2 ≤ ((k : ℝ) / 6) ^ 2 by
        have h1 : 200 * Real.sqrt (((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2)) ≤ (k : ℝ) / 6 := by
          nlinarith [Real.sqrt_nonneg (((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2))]
        linarith
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))]
      -- Suffices `40000 * (k + 1) * (4 * s) ≤ k^2 / 36`, i.e., `(5760000 * (k + 1))^4 * s^4 ≤ (k^2)^4`
      have hprod_le : 40000 * ((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2) ≤ 160000 * ((k : ℝ) + 2) * s := by
        have hk12 : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by push_cast; linarith
        calc 40000 * ((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) + 2)
            ≤ 40000 * ((k : ℝ) + 2) * (4 * s) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk12 (by norm_num)) hlogk_le
                (Real.log_nonneg (by linarith)) (by positivity)
          _ = 160000 * ((k : ℝ) + 2) * s := by ring
      have hroot4 : 5760000 * ((k : ℝ) + 2) * s ≤ (k : ℝ) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hk2_le : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by linarith
        have hs4_le : s ^ 4 ≤ 2 * (k : ℝ) := by rw [hs4]; exact hk2_le
        have h10_8 : (11520000 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
        have hpow_c : (11520000 : ℝ) ^ 4 * 2 ≤ (k : ℝ) ^ 3 := by
          have hc1 : (11520000 : ℝ) ^ 4 ≤ ((10 : ℝ) ^ 8) ^ 4 := pow_le_pow_left₀ (by norm_num) h10_8 4
          have hc2 : ((10 : ℝ) ^ 8) ^ 4 * 2 ≤ ((10 : ℝ) ^ 12) ^ 3 := by
            rw [← pow_mul, ← pow_mul]
            calc (10 : ℝ) ^ 32 * 2 ≤ (10 : ℝ) ^ 32 * (10 : ℝ) ^ 4 :=
                  mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
              _ = (10 : ℝ) ^ 36 := by rw [← pow_add]
          have hc3 : ((10 : ℝ) ^ 12) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hk_big 3
          exact (mul_le_mul_of_nonneg_right hc1 (by norm_num)).trans (hc2.trans hc3)
        have hpow4 : (11520000 * s) ^ 4 ≤ (k : ℝ) ^ 4 := by
          calc (11520000 * s) ^ 4 = (11520000 : ℝ) ^ 4 * s ^ 4 := mul_pow _ _ _
            _ ≤ (11520000 : ℝ) ^ 4 * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hs4_le (by positivity)
            _ = ((11520000 : ℝ) ^ 4 * 2) * (k : ℝ) := by ring
            _ ≤ (k : ℝ) ^ 3 * (k : ℝ) := mul_le_mul_of_nonneg_right hpow_c hk_nn
            _ = (k : ℝ) ^ 4 := by ring
        have hlin_s : 11520000 * s ≤ (k : ℝ) := by
          by_contra hgt; push Not at hgt
          have hlt := pow_lt_pow_left₀ hgt hk_nn (by norm_num : 4 ≠ 0)
          exact not_lt_of_ge hpow4 hlt
        calc 5760000 * ((k : ℝ) + 2) * s ≤ 5760000 * (2 * (k : ℝ)) * s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2_le (by norm_num)) hs_pos.le
          _ = (k : ℝ) * (11520000 * s) := by ring
          _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hlin_s hk_nn
          _ = (k : ℝ) ^ 2 := (sq _).symm
      linarith
    have hd_k_le : ‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ‖deriv φ 0‖ * (2 : ℝ) ^ (k / 2) := by
      have hpos0 : 0 < ‖deriv φ 0‖ :=
        norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn (Metric.mem_ball_self zero_lt_one))
      have hposk : 0 < ‖deriv φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ :=
        norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn Metric.isOpen_ball hφ hbij.injOn (by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (dyadR_nonneg k), mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact dyadR_lt_one k))
      have hexp := Real.exp_le_exp.mpr (hlog_le.trans hsqrt_le)
      rw [Real.exp_log (div_pos hposk hpos0), ← Real.log_pow, Real.exp_log (by positivity)] at hexp
      exact (div_le_iff₀ hpos0).mp hexp |> fun h => by linarith
    -- MVT on `[min r₁ r₂, max r₁ r₂] ⊆ [dyadR k, dyadR (k + 1)]`!
    set u : ℂ := Complex.exp (Complex.I * θ)
    have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hderiv_bd : ∀ t ∈ Set.Icc (dyadR k) (dyadR (k + 1)),
        ‖deriv φ ((t : ℂ) * u) * u‖ ≤ Real.exp 24 * ‖deriv φ 0‖ * (2 : ℝ) ^ (k / 2) := fun t ht => by
      rw [norm_mul, hu_norm, mul_one]
      calc ‖deriv φ ((t : ℂ) * u)‖ ≤ Real.exp 24 * ‖deriv φ ((dyadR k : ℂ) * u)‖ := hstep_deriv k t ht
        _ ≤ Real.exp 24 * (‖deriv φ 0‖ * (2 : ℝ) ^ (k / 2)) :=
            mul_le_mul_of_nonneg_left hd_k_le (Real.exp_pos 24).le
        _ = Real.exp 24 * ‖deriv φ 0‖ * (2 : ℝ) ^ (k / 2) := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => φ ((t : ℂ) * u)) (f' := fun t : ℝ => deriv φ ((t : ℂ) * u) * u)
      (C := Real.exp 24 * ‖deriv φ 0‖ * (2 : ℝ) ^ (k / 2)) (fun t ht => by
        have htu : (t : ℂ) * u ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ((dyadR_nonneg k).trans ht.1), hu_norm, mul_one]
          exact ht.2.trans_lt (dyadR_lt_one (k + 1))
        have hd1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by simpa using Complex.ofRealCLM.hasDerivAt.mul_const u
        have hd2 := (hφ.differentiableAt (Metric.isOpen_ball.mem_nhds htu)).hasDerivAt.scomp t hd1
        have hd3 : HasDerivAt (fun s : ℝ => φ ((s : ℂ) * u)) (deriv φ ((t : ℂ) * u) * u) t := by
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using hd2
        exact hd3.hasDerivWithinAt)
      hderiv_bd (convex_Icc (dyadR k) (dyadR (k + 1))) hr₁ hr₂
    have hlen_le : ‖r₂ - r₁‖ ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
      rw [Real.norm_eq_abs, abs_le]
      have h1mk : 1 - dyadR k ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
        unfold dyadR
        have hden : (1 : ℝ) ≤ 1 + (2 : ℝ)⁻¹ ^ k := by linarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) k]
        have heq : 1 - (1 - (2 : ℝ)⁻¹ ^ k) / (1 + (2 : ℝ)⁻¹ ^ k) = 2 * (2 : ℝ)⁻¹ ^ k / (1 + (2 : ℝ)⁻¹ ^ k) := by
          field_simp [(show (1 : ℝ) + (2 : ℝ)⁻¹ ^ k ≠ 0 by positivity)]; ring
        rw [heq]; exact div_le_self (by positivity) hden
      have hdyad_diff : dyadR (k + 1) - dyadR k ≤ 2 * (2 : ℝ)⁻¹ ^ k := by linarith [dyadR_lt_one (k + 1)]
      constructor <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
    have hpow_comb : (2 : ℝ) ^ (k / 2) * (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (k / 2) := by
      have h1 : (2 : ℝ) ^ (k / 2) * (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ (k - k / 2) := by
        rw [inv_pow, inv_pow, ← div_eq_mul_inv, inv_eq_one_div,
          div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
          Nat.add_sub_cancel' (Nat.div_le_self k 2)]
      rw [h1]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : k / 2 ≤ k - k / 2)
    calc ‖φ ((r₂ : ℂ) * u) - φ ((r₁ : ℂ) * u)‖
        ≤ Real.exp 24 * ‖deriv φ 0‖ * (2 : ℝ) ^ (k / 2) * ‖r₂ - r₁‖ := hmvt
      _ ≤ Real.exp 24 * ‖deriv φ 0‖ * (2 : ℝ) ^ (k / 2) * (2 * (2 : ℝ)⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left hlen_le (by positivity)
      _ = Real.exp 24 * ‖deriv φ 0‖ * 2 * ((2 : ℝ) ^ (k / 2) * (2 : ℝ)⁻¹ ^ k) := by ring
      _ ≤ Real.exp 24 * ‖deriv φ 0‖ * 2 * (2 : ℝ)⁻¹ ^ (k / 2) :=
          mul_le_mul_of_nonneg_left hpow_comb (by positivity)
  -- Telescope across blocks `[dyadR N, 1)`: `φ(r e^{iθ})` is Cauchy along `𝓝[<] 1`!
  set C_rad : ℝ := Real.exp 24 * ‖deriv φ 0‖ * 2
  have hC_nn : 0 ≤ C_rad := by positivity
  have htelescope : ∀ N ≥ K₁, ∀ m : ℕ,
      ‖φ ((dyadR (N + m) : ℂ) * Complex.exp (Complex.I * θ)) -
        φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        4 * C_rad * (2 : ℝ)⁻¹ ^ (N / 2) := by
    intro N hN m
    have hsum : ∀ n : ℕ,
        ‖φ ((dyadR (N + n) : ℂ) * Complex.exp (Complex.I * θ)) -
          φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
          ∑ j ∈ Finset.range n, C_rad * (2 : ℝ)⁻¹ ^ ((N + j) / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep := hblock_decay (N + n) (by omega) (dyadR (N + n)) ⟨le_rfl, (dyadR_strictMono (Nat.lt_succ_self _)).le⟩
          (dyadR (N + n + 1)) ⟨(dyadR_strictMono (Nat.lt_succ_self _)).le, le_rfl⟩
        calc ‖φ ((dyadR (N + (n + 1)) : ℂ) * Complex.exp (Complex.I * θ)) -
                φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖
            ≤ ‖φ ((dyadR (N + n + 1) : ℂ) * Complex.exp (Complex.I * θ)) -
                φ ((dyadR (N + n) : ℂ) * Complex.exp (Complex.I * θ))‖ +
              ‖φ ((dyadR (N + n) : ℂ) * Complex.exp (Complex.I * θ)) -
                φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ := by
                  have h := norm_add_le
                    (φ ((dyadR (N + n + 1) : ℂ) * Complex.exp (Complex.I * θ)) -
                      φ ((dyadR (N + n) : ℂ) * Complex.exp (Complex.I * θ)))
                    (φ ((dyadR (N + n) : ℂ) * Complex.exp (Complex.I * θ)) -
                      φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ)))
                  rw [sub_add_sub_cancel] at h
                  simpa [Nat.add_assoc] using h
          _ ≤ C_rad * (2 : ℝ)⁻¹ ^ ((N + n) / 2) + ∑ j ∈ Finset.range n, C_rad * (2 : ℝ)⁻¹ ^ ((N + j) / 2) := by
              exact add_le_add hstep ih
          _ = (∑ j ∈ Finset.range n, C_rad * (2 : ℝ)⁻¹ ^ ((N + j) / 2)) + C_rad * (2 : ℝ)⁻¹ ^ ((N + n) / 2) := by
              exact add_comm _ _
    refine (hsum m).trans ?_
    -- Pair even/odd indices: `∑_{j < m} (2⁻¹)^((N+j)/2) ≤ 4 * (2⁻¹)^(N/2)`!
    have hgeom : ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ ((N + j) / 2) ≤ 4 * (2 : ℝ)⁻¹ ^ (N / 2) := by
      have hterm : ∀ j : ℕ, (2 : ℝ)⁻¹ ^ ((N + j) / 2) ≤ (2 : ℝ)⁻¹ ^ (N / 2) * (2 : ℝ)⁻¹ ^ (j / 2) := fun j => by
        rw [← pow_add]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have hsum2 : ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j / 2) ≤ 4 := by
        have hstep2 : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n), (2 : ℝ)⁻¹ ^ (j / 2) ≤ 4 - 4 * (2 : ℝ)⁻¹ ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            have h2n : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
            rw [h2n, Finset.sum_range_succ, Finset.sum_range_succ]
            have hd1 : (2 * n) / 2 = n := by omega
            have hd2 : (2 * n + 1) / 2 = n := by omega
            rw [hd1, hd2, pow_succ]
            linarith
        have hmono : ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j / 2) ≤ ∑ j ∈ Finset.range (2 * m), (2 : ℝ)⁻¹ ^ (j / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
        linarith [hstep2 m, show (0 : ℝ) ≤ 4 * (2 : ℝ)⁻¹ ^ m by positivity]
      calc ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ ((N + j) / 2)
          ≤ ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (N / 2) * (2 : ℝ)⁻¹ ^ (j / 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (2 : ℝ)⁻¹ ^ (N / 2) * ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j / 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ)⁻¹ ^ (N / 2) * 4 := mul_le_mul_of_nonneg_left hsum2 (by positivity)
        _ = 4 * (2 : ℝ)⁻¹ ^ (N / 2) := mul_comm _ _
    calc ∑ j ∈ Finset.range m, C_rad * (2 : ℝ)⁻¹ ^ ((N + j) / 2)
        = C_rad * ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ ((N + j) / 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_rad * (4 * (2 : ℝ)⁻¹ ^ (N / 2)) := mul_le_mul_of_nonneg_left hgeom hC_nn
      _ = 4 * C_rad * (2 : ℝ)⁻¹ ^ (N / 2) := by ring
  -- Hence the sequence `φ (dyadR k * e^{iθ})` is Cauchy, converges to `p`, AND `φ (r * e^{iθ}) → p` as `r → 1⁻`!
  have hcau_seq : CauchySeq (fun k : ℕ => φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < 8 * (C_rad + 1) by positivity))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    set N : ℕ := max K₁ (2 * M)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_N : ‖φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ)) -
        φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ 4 * C_rad * (2 : ℝ)⁻¹ ^ (N / 2) := by
      have heq : m = N + (m - N) := by omega
      rw [heq]; exact htelescope N (le_max_left _ _) (m - N)
    have hn_N : ‖φ ((dyadR n : ℂ) * Complex.exp (Complex.I * θ)) -
        φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ 4 * C_rad * (2 : ℝ)⁻¹ ^ (N / 2) := by
      have heq : n = N + (n - N) := by omega
      rw [heq]; exact htelescope N (le_max_left _ _) (n - N)
    have hN2 : M ≤ N / 2 := by omega
    have hpow_lt : (2 : ℝ)⁻¹ ^ (N / 2) < ε / (8 * (C_rad + 1)) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hN2).trans_lt hM
    have h8 : 8 * C_rad * (2 : ℝ)⁻¹ ^ (N / 2) < ε := by
      have h1 := (lt_div_iff₀ (show (0 : ℝ) < 8 * (C_rad + 1) by positivity)).mp hpow_lt
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (N / 2)]
    rw [dist_eq_norm]
    have htri : ‖φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ)) - φ ((dyadR n : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ‖φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ)) - φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ +
        ‖φ ((dyadR n : ℂ) * Complex.exp (Complex.I * θ)) - φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ := by
      rw [norm_sub_rev (φ ((dyadR n : ℂ) * Complex.exp (Complex.I * θ)))]
      have h := norm_add_le
        (φ ((dyadR m : ℂ) * Complex.exp (Complex.I * θ)) - φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ)))
        (φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ)) - φ ((dyadR n : ℂ) * Complex.exp (Complex.I * θ)))
      rwa [sub_add_sub_cancel] at h
    linarith
  obtain ⟨p, hp_seq⟩ := cauchySeq_tendsto_of_complete hcau_seq
  have hp_rad : Tendsto (fun r : ℝ => φ ((r : ℂ) * Complex.exp (Complex.I * θ))) (𝓝[<] 1) (𝓝 p) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp_seq (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < 2 * (C_rad + 1) by positivity))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    set N : ℕ := max (max K₁ N₁) (2 * M)
    have hdyad_lt1 : dyadR N < 1 := dyadR_lt_one N
    filter_upwards [Ioo_mem_nhdsLT hdyad_lt1] with r ⟨hrN, hr1⟩
    -- Find `k ≥ N` such that `r ∈ [dyadR k, dyadR (k + 1)]`!
    have hex_k : ∃ k : ℕ, r < dyadR k := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hr1) (by norm_num : (0 : ℝ) < 2))
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨k, ?_⟩
      have h1mk : 1 - dyadR k ≤ 2 * (2 : ℝ)⁻¹ ^ k := by
        unfold dyadR
        have hden : (1 : ℝ) ≤ 1 + (2 : ℝ)⁻¹ ^ k := by linarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) k]
        have heq : 1 - (1 - (2 : ℝ)⁻¹ ^ k) / (1 + (2 : ℝ)⁻¹ ^ k) = 2 * (2 : ℝ)⁻¹ ^ k / (1 + (2 : ℝ)⁻¹ ^ k) := by
          field_simp [(show (1 : ℝ) + (2 : ℝ)⁻¹ ^ k ≠ 0 by positivity)]; ring
        rw [heq]; exact div_le_self (by positivity) hden
      linarith
    classical
    let k₁ := Nat.find hex_k
    have hk₁_gt : r < dyadR k₁ := Nat.find_spec hex_k
    have hk₁_gt_N : N < k₁ := by
      by_contra hle; push Not at hle
      have : dyadR k₁ ≤ dyadR N := dyadR_strictMono.monotone hle
      linarith
    set k : ℕ := k₁ - 1
    have hk_ge_N : N ≤ k := by omega
    have hk_succ : k + 1 = k₁ := by omega
    have hr_ge_k : dyadR k ≤ r := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_k (by omega : k < k₁) hlt
    have hr_le_k1 : r ≤ dyadR (k + 1) := by rw [hk_succ]; exact hk₁_gt.le
    have hosc := hblock_decay k ((le_max_left K₁ N₁).trans ((le_max_left _ _).trans hk_ge_N))
      (dyadR k) ⟨le_rfl, (dyadR_strictMono (Nat.lt_succ_self k)).le⟩ r ⟨hr_ge_k, hr_le_k1⟩
    have hosc_lt : ‖φ ((r : ℂ) * Complex.exp (Complex.I * θ)) -
        φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))‖ < ε / 2 := by
      have hk2 : M ≤ k / 2 := by omega
      have hpow_lt : (2 : ℝ)⁻¹ ^ (k / 2) < ε / (2 * (C_rad + 1)) :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hk2).trans_lt hM
      have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * (C_rad + 1) by positivity)).mp hpow_lt
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (k / 2)]
    have hseq_lt := hN₁ k ((le_max_right K₁ N₁).trans ((le_max_left _ _).trans hk_ge_N))
    calc dist (φ ((r : ℂ) * Complex.exp (Complex.I * θ))) p
        ≤ dist (φ ((r : ℂ) * Complex.exp (Complex.I * θ))) (φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))) +
          dist (φ ((dyadR k : ℂ) * Complex.exp (Complex.I * θ))) p := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) hseq_lt
      _ = ε := by ring
  -- Finally prove `p ∈ frontier U`: `p ∈ closure U` and `p ∉ interior U = U`!
  have hp_cl : p ∈ closure U := by
    refine mem_closure_of_tendsto hp_rad ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    apply hbij.mapsTo
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hp_notU : p ∉ U := by
    intro hpU
    obtain ⟨w, hw_ball, hφw⟩ := hbij.surjOn hpU
    have hψp : ψ p = w := by rw [← hφw, hleft w hw_ball]
    have hψ_cont : ContinuousAt ψ p := hψ.continuousOn.continuousAt (hU_open.mem_nhds hpU)
    have ht_ψ := hψ_cont.tendsto.comp hp_rad
    have ht_id : Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (Complex.I * θ)) (𝓝[<] 1) (𝓝 (Complex.exp (Complex.I * θ))) := by
      have h1 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      simpa using h1.mul_const (Complex.exp (Complex.I * θ))
    have hev_eq : (fun r : ℝ => ψ (φ ((r : ℂ) * Complex.exp (Complex.I * θ)))) =ᶠ[𝓝[<] 1]
        fun r : ℝ => (r : ℂ) * Complex.exp (Complex.I * θ) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact hleft _ (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr0, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr1)
    have hw_eq : ψ p = Complex.exp (Complex.I * θ) :=
      tendsto_nhds_unique (ht_ψ.congr' hev_eq) ht_id
    have hnorm1 : ‖w‖ = 1 := by
      rw [← hψp, hw_eq, mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
    have hlt1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    linarith
  have hrad_eq : radialLimit φ θ = p := by
    have hlim := tendsto_nhds_limUnder ⟨p, hp_rad⟩
    exact tendsto_nhds_unique hlim hp_rad
  have htail : ∀ N ≥ max (K₀ + 1) 1000000000000,
      ‖p - φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        4 * (Real.exp 24 * ‖deriv φ 0‖ * 2) * (2 : ℝ)⁻¹ ^ (N / 2) := by
    intro N hN
    have ht_shift : Tendsto (fun m : ℕ => ‖φ ((dyadR (m + N) : ℂ) * Complex.exp (Complex.I * θ)) -
        φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖) atTop
        (𝓝 ‖p - φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))‖) :=
      ((hp_seq.comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds).norm
    exact le_of_tendsto ht_shift (Filter.Eventually.of_forall fun m => by
      simpa [Nat.add_comm m N] using htelescope N hN m)
  rw [hrad_eq]
  exact ⟨hp_rad, ⟨hp_cl, by rwa [hU_open.interior_eq]⟩, htail⟩

/-- `radialLimit φ` is continuous on the closed set `{θ | MakarovGoodAt φ K θ}` (uniform limit of
continuous functions `θ ↦ φ (dyadR N * e^{iθ})`). -/
theorem continuousOn_radialLimit_makarovGoodAt {U : Set ℂ} (hU_open : IsOpen U)
    {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ U)
    (hbij : Set.BijOn φ (Metric.ball 0 1) U)
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w)
    (K : ℕ) :
    ContinuousOn (radialLimit φ) {θ : ℝ | MakarovGoodAt φ K θ} := by
  let S : Set ℝ := {θ : ℝ | MakarovGoodAt φ K θ}
  let fn : ℕ → ℝ → ℂ := fun N θ => φ ((dyadR N : ℂ) * Complex.exp (Complex.I * θ))
  have hcont_fn : ∀ N : ℕ, ContinuousOn (fn N) S := fun N =>
    (hφ.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      fun θ => by
        dsimp only [Pi.mul_apply, Function.comp_apply]
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (dyadR_nonneg N), mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact dyadR_lt_one N).continuousOn
  have hunif : TendstoUniformlyOn fn (radialLimit φ) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set C : ℝ := 4 * (Real.exp 24 * ‖deriv φ 0‖ * 2)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (show (0 : ℝ) < C + 1 by positivity))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    filter_upwards [Filter.eventually_ge_atTop (max (max (K + 1) 1000000000000) (2 * M))] with N hN θ hθ
    have hN1 : max (K + 1) 1000000000000 ≤ N := (le_max_left _ _).trans hN
    have hN2 : M ≤ N / 2 := by have := (le_max_right _ _).trans hN; omega
    have htail := (makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hθ).2.2 N hN1
    rw [dist_eq_norm]
    have hpow : (2 : ℝ)⁻¹ ^ (N / 2) < ε / (C + 1) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hN2).trans_lt hM
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < C + 1 by positivity)).mp hpow
    have hCnn : 0 ≤ C := by dsimp [C]; positivity
    have hpn : 0 ≤ (2 : ℝ)⁻¹ ^ (N / 2) := by positivity
    have htail' : ‖radialLimit φ θ - fn N θ‖ ≤ C * (2 : ℝ)⁻¹ ^ (N / 2) := by
      dsimp only [fn, C]; exact htail
    have hlt : C * (2 : ℝ)⁻¹ ^ (N / 2) < ε := by
      calc C * (2 : ℝ)⁻¹ ^ (N / 2) ≤ (C + 1) * (2 : ℝ)⁻¹ ^ (N / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hpn
        _ = (2 : ℝ)⁻¹ ^ (N / 2) * (C + 1) := mul_comm _ _
        _ < ε := h1
    exact lt_of_le_of_lt htail' hlt
  exact hunif.continuousOn (Filter.Eventually.of_forall hcont_fn).frequently

/-- **Makarov's almost-everywhere distortion & radial limit theorem** (combining `ae_exists_makarovGoodAt`
and `makarovGoodAt_tendsto_radialLimit`). -/
theorem ae_makarov_good_and_radial_limit {U : Set ℂ} (hU_open : IsOpen U)
    {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hψ : DifferentiableOn ℂ ψ U)
    (hbij : Set.BijOn φ (Metric.ball 0 1) U)
    (hleft : ∀ w ∈ Metric.ball (0 : ℂ) 1, ψ (φ w) = w) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))),
      (∃ K : ℕ, MakarovGoodAt φ K θ) ∧
      (radialLimit φ θ ∈ frontier U ∧
        Tendsto (fun r : ℝ => φ ((r : ℂ) * Complex.exp (Complex.I * θ))) (𝓝[<] 1) (𝓝 (radialLimit φ θ))) := by
  filter_upwards [ae_exists_makarovGoodAt hφ hbij.injOn] with θ ⟨K, hK⟩
  have hrad := makarovGoodAt_tendsto_radialLimit hU_open hφ hψ hbij hleft hK
  exact ⟨⟨K, hK⟩, hrad.2.1, hrad.1⟩

end

end Conjectures.BrownianBuriedPoints.LandingMakarovMGF
