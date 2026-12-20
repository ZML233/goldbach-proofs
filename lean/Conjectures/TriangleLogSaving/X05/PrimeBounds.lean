import Mathlib
import Conjectures.TriangleLogSaving.W01
import Conjectures.TriangleLogSaving.Am110a
import Conjectures.TriangleLogSaving.X05.Tents
import Conjectures.TriangleLogSaving.X05.Queue
import Conjectures.TriangleLogSaving.X05.MacroBase
import Conjectures.TriangleLogSaving.X05.BandFlatten


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Prime

open Finset MeasureTheory Filter
open AM110Seed AM110Tent AM110Proof
open AnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.PrimeDistribution
open X05Tents X05Queue X05Macro X05Band
open scoped Classical ArithmeticFunction.vonMangoldt Interval Topology

/-! ### 1. Shared Integrated Explicit Formula from `AM110Proof.compare_spec` -/

/-- Exact value of the integral of `(T / 2) * tent (T * (x - u))` over `u ∈ ℝ` is `1 / 2`. -/
lemma integral_tent_shift {T x : ℝ} (hT : 0 < T) :
    (∫ u : ℝ, (T / 2) * tent (T * (x - u))) = 1 / 2 := by
  have heq : (fun u : ℝ => (T / 2) * tent (T * (x - u))) =
      fun u => (1 / 2 : ℝ) * tentScaled T (u - x) := by
    ext u; unfold tentScaled
    have h1 : tent (T * (x - u)) = tent (T * (u - x)) := by
      rw [← tent_even]; congr 1; ring
    rw [h1]; ring
  rw [heq, integral_const_mul]
  have htr : (∫ u : ℝ, tentScaled T (u - x)) = ∫ u : ℝ, tentScaled T u :=
    integral_sub_right_eq_self (tentScaled T) x
  rw [htr, tentScaled_mass hT, mul_one]

/-- Integrability of `u ↦ (T / 2) * tent (T * (x - u))` on `ℝ`. -/
lemma integrable_tent_shift {T x : ℝ} (hT : 0 < T) :
    Integrable (fun u : ℝ => (T / 2) * tent (T * (x - u))) := by
  have hc : Continuous (fun u : ℝ => (T / 2) * tent (T * (x - u))) :=
    continuous_const.mul (tent_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (x - 1 / T) (x + 1 / T)) isCompact_Icc
  intro u hu
  by_contra hnot
  apply hu
  have habs : 1 / T ≤ |x - u| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · exact (show 1 / T ≤ x - u by linarith).trans (le_abs_self _)
    · exact (show 1 / T ≤ -(x - u) by linarith).trans (neg_le_abs _)
  have h1 : 1 ≤ |T * (x - u)| := by
    rw [abs_mul, abs_of_pos hT]
    have := mul_le_mul_of_nonneg_left habs hT.le
    rwa [mul_one_div_cancel hT.ne'] at this
  simp [tent_zero h1]

/-- For any `α ≤ β`, the interval integral of `(T / 2) * tent (T * (x - u))` over `[α, β]`
lies in `[0, 1 / 2]`. -/
lemma integral_tent_shift_bounds {T x α β : ℝ} (hT : 0 < T) (hαβ : α ≤ β) :
    0 ≤ (∫ u in α..β, (T / 2) * tent (T * (x - u))) ∧
    (∫ u in α..β, (T / 2) * tent (T * (x - u))) ≤ 1 / 2 := by
  have hnn : ∀ u : ℝ, 0 ≤ (T / 2) * tent (T * (x - u)) := fun u =>
    mul_nonneg (by positivity) (tent_nonneg _)
  constructor
  · exact intervalIntegral.integral_nonneg hαβ fun u _ => hnn u
  · rw [intervalIntegral.integral_of_le hαβ]
    calc
      (∫ u in Set.Ioc α β, (T / 2) * tent (T * (x - u)))
        ≤ ∫ u : ℝ, (T / 2) * tent (T * (x - u)) :=
          setIntegral_le_integral (integrable_tent_shift hT) (Filter.Eventually.of_forall hnn)
      _ = 1 / 2 := integral_tent_shift hT

/-- If `x ≤ α - 1/T` or `β + 1/T ≤ x`, the shifted tent vanishes identically on `[α, β]`. -/
lemma integral_tent_shift_eq_zero {T x α β : ℝ} (hT : 0 < T) (hαβ : α ≤ β)
    (hout : x ≤ α - 1 / T ∨ β + 1 / T ≤ x) :
    (∫ u in α..β, (T / 2) * tent (T * (x - u))) = 0 := by
  rw [← intervalIntegral.integral_zero (a := α) (b := β)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hαβ] at hu
  have habs : 1 / T ≤ |x - u| := by
    rcases hout with h1 | h2
    · exact (show 1 / T ≤ -(x - u) by linarith [hu.1]).trans (neg_le_abs _)
    · exact (show 1 / T ≤ x - u by linarith [hu.2]).trans (le_abs_self _)
  have h1 : 1 ≤ |T * (x - u)| := by
    rw [abs_mul, abs_of_pos hT]
    have := mul_le_mul_of_nonneg_left habs hT.le
    rwa [mul_one_div_cancel hT.ne'] at this
  simp [tent_zero h1]

/-- If `α + 1/T ≤ x ≤ β - 1/T`, the entire support of the shifted tent lies in `(α, β]`,
so its integral over `[α, β]` is exactly `1 / 2`. -/
lemma integral_tent_shift_eq_half {T x α β : ℝ} (hT : 0 < T)
    (hlo : α + 1 / T ≤ x) (hhi : x ≤ β - 1 / T) :
    (∫ u in α..β, (T / 2) * tent (T * (x - u))) = 1 / 2 := by
  have hsupp : Function.support (fun u : ℝ => (T / 2) * tent (T * (x - u))) ⊆ Set.Ioc α β := by
    intro u hu
    by_contra hnot
    apply hu
    have habs : 1 / T ≤ |x - u| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with h1 | h2
      · exact (show 1 / T ≤ x - u by linarith).trans (le_abs_self _)
      · exact (show 1 / T ≤ -(x - u) by linarith).trans (neg_le_abs _)
    have h1 : 1 ≤ |T * (x - u)| := by
      rw [abs_mul, abs_of_pos hT]
      have := mul_le_mul_of_nonneg_left habs hT.le
      rwa [mul_one_div_cancel hT.ne'] at this
    simp [tent_zero h1]
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp, integral_tent_shift hT]

/-- Exact two-sided bounds for `(physicalPole (tentWindow T u) 1).re` when `1/T ≤ u`. -/
lemma physicalPole_one_bounds {T u : ℝ} (hT : 0 < T) (hu : 1 / T ≤ u) :
    (1 / 2) * Real.exp ((u - 1 / T) / 2) ≤ (physicalPole (tentWindow T u) 1).re ∧
    (physicalPole (tentWindow T u) 1).re ≤ (1 / 2) * Real.exp ((u + 1 / T) / 2) := by
  let g : ℝ → ℝ := fun x => tentWindow T u x * Real.exp (x / 2)
  have h1T_pos : 0 < 1 / T := by positivity
  have hre : (physicalPole (tentWindow T u) 1).re = ∫ x in Set.Ioi (0 : ℝ), g x := by
    unfold physicalPole
    have hint : IntegrableOn (fun x : ℝ => (tentWindow T u x : ℂ) * Complex.exp ((1 - 1 / 2) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
      (tentWindow_integrable hT u (1 - 1 / 2)).integrableOn
    have hri := integral_re hint
    change (∫ x in Set.Ioi (0 : ℝ), ((tentWindow T u x : ℂ) * Complex.exp ((1 - 1 / 2) * (x : ℂ))).re) =
        (∫ x in Set.Ioi (0 : ℝ), (tentWindow T u x : ℂ) * Complex.exp ((1 - 1 / 2) * (x : ℂ))).re at hri
    rw [← hri]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hexp : Complex.exp (((1 : ℂ) - 1 / 2) * (x : ℂ)) = (Real.exp (x / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  let h : ℝ → ℝ := fun x => (T / 2) * tent (T * (u - x))
  have hmatch : ∀ x ∈ Set.Ioi (0 : ℝ), tentWindow T u x = h x := by
    intro x hx
    rw [tentWindow_pos hT hu hx.le]
    dsimp only [h]; congr 1; rw [← tent_even]; congr 1; ring
  have hsupp : Function.support h ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    by_contra hnot
    have hx0 : x ≤ 0 := le_of_not_gt hnot
    apply hx
    have h1 : 1 ≤ |T * (u - x)| := by
      rw [abs_mul, abs_of_pos hT, abs_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_left (show 1 / T ≤ u - x by linarith) hT.le
      rwa [mul_one_div_cancel hT.ne'] at this
    simp [h, tent_zero h1]
  have hint_h : (∫ x in Set.Ioi (0 : ℝ), h x) = 1 / 2 := by
    rw [← integral_indicator measurableSet_Ioi, Set.indicator_eq_self.mpr hsupp]
    exact integral_tent_shift hT
  have hIg : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have h1 := (tentWindow_integrable hT u (1 / 2 : ℂ)).integrableOn (s := Set.Ioi (0 : ℝ))
    have h2 : IntegrableOn (fun x : ℝ => ((tentWindow T u x : ℂ) * Complex.exp ((1 / 2 : ℂ) * (x : ℂ))).re) (Set.Ioi (0 : ℝ)) :=
      h1.re
    refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only [g]
    have hexp : Complex.exp ((1 / 2 : ℂ) * (x : ℂ)) = (Real.exp (x / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hIh : IntegrableOn h (Set.Ioi (0 : ℝ)) := (integrable_tent_shift hT).integrableOn
  constructor
  · calc
      (1 / 2) * Real.exp ((u - 1 / T) / 2)
        = ∫ x in Set.Ioi (0 : ℝ), h x * Real.exp ((u - 1 / T) / 2) := by
            rw [integral_mul_const, hint_h]
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
            refine setIntegral_mono_on (hIh.mul_const _) hIg measurableSet_Ioi fun x hx => ?_
            dsimp only [g]; rw [hmatch x hx]
            by_cases h0 : h x = 0
            · simp [h0]
            · have hband := tentWindow_pos_band hT hu hx.le (by rwa [hmatch x hx])
              have hnn : 0 ≤ h x := mul_nonneg (by positivity) (tent_nonneg _)
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hband.1])) hnn
  · calc
      (∫ x in Set.Ioi (0 : ℝ), g x)
        ≤ ∫ x in Set.Ioi (0 : ℝ), h x * Real.exp ((u + 1 / T) / 2) := by
            refine setIntegral_mono_on hIg (hIh.mul_const _) measurableSet_Ioi fun x hx => ?_
            dsimp only [g]; rw [hmatch x hx]
            by_cases h0 : h x = 0
            · simp [h0]
            · have hband := tentWindow_pos_band hT hu hx.le (by rwa [hmatch x hx])
              have hnn : 0 ≤ h x := mul_nonneg (by positivity) (tent_nonneg _)
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hband.2])) hnn
      _ = (1 / 2) * Real.exp ((u + 1 / T) / 2) := by rw [integral_mul_const, hint_h]

/-- Finite-sum representation of `primeWave T u` when `Real.exp (u + 1/T) ≤ M + 1`. -/
lemma primeWave_eq_sum {T u : ℝ} {M : ℕ} (hT : 0 < T) (hu : 1 / T ≤ u)
    (hM : Real.exp (u + 1 / T) ≤ (M : ℝ) + 1) :
    primeWave T u = ∑ k ∈ Icc 1 M, pulse T u k := by
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  unfold primeWave
  have hpt : ∀ k : ℕ, primeTerm (tentWindow T u) k = (pulse T u k : ℂ) := fun k => by
    have := pulse_prime_eq hT hu k
    rwa [abs_of_nonneg hu0] at this
  simp_rw [hpt]
  rw [tsum_eq_sum (s := Icc 1 M)]
  · rw [← Complex.ofReal_sum, Complex.ofReal_re]
  · intro k hk
    have hzero : pulse T u k = 0 := by
      by_cases hk0 : k = 0
      · subst hk0; simp [pulse]
      · by_contra hne
        have hband := pulse_in_band hT hne
        have hlog : Real.log (k : ℝ) ≤ u + 1 / T := by linarith [hband.1]
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hle : (k : ℝ) ≤ Real.exp (u + 1 / T) := by
          rw [← Real.exp_log hkpos]; exact Real.exp_le_exp.mpr hlog
        have hkM : k ≤ M := by
          have hlt : (k : ℝ) < ((M + 1 : ℕ) : ℝ) := by
            push_cast
            by_contra hge; push Not at hge
            have heq : (k : ℝ) = Real.exp (u + 1 / T) := le_antisymm hle (hM.trans hge)
            have hlog_eq : Real.log (k : ℝ) = u + 1 / T := by rw [heq, Real.log_exp]
            have h1 : 1 ≤ |T * (Real.log (k : ℝ) - u)| := by
              rw [hlog_eq, add_sub_cancel_left, mul_one_div_cancel hT.ne', abs_one]
            exact hne (by simp [pulse, tent_zero h1])
          have : k < M + 1 := by exact_mod_cast hlt
          omega
        exact hk (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkM⟩)
    simp [hzero]

/-- Continuity of `primeWave T` on `[α, β]` for `1/T ≤ α ≤ β`. -/
lemma primeWave_continuousOn {T α β : ℝ} (hT : 0 < T) (hα : 1 / T ≤ α) :
    ContinuousOn (primeWave T) (Set.Icc α β) := by
  let M := ⌊Real.exp (β + 1 / T)⌋₊
  have hcongr : Set.EqOn (primeWave T) (fun u => ∑ k ∈ Icc 1 M, pulse T u k) (Set.Icc α β) := by
    intro u hu
    apply primeWave_eq_sum hT (hα.trans hu.1)
    exact (Real.exp_le_exp.mpr (by linarith [hu.2])).trans (Nat.lt_floor_add_one _).le
  exact (continuous_finsetSum _ fun k _ => pulse_cont T k).continuousOn.congr hcongr

/-- Interval integrability of `(physicalPole (tentWindow T u) 1).re` and `(trivialWave T u).re`
on `[α, β]` when `2/T ≤ α ≤ β`. -/
lemma pole_and_trivial_intervalIntegrable {Z : ZetaZeroEnumeration} (hRH : RiemannHypothesis)
    {T α β : ℝ} (hT : 0 < T) (hα : 2 / T ≤ α) (hαβ : α ≤ β) (hW : Summable (W Z T)) :
    IntervalIntegrable (fun u => (physicalPole (tentWindow T u) 1).re) volume α β ∧
    IntervalIntegrable (fun u => (trivialWave T u).re) volume α β := by
  have h1T_pos : 0 < 1 / T := by positivity
  have hα1 : 1 / T ≤ α := le_trans (div_le_div_of_nonneg_right (by norm_num) hT.le) hα
  have hP_cont : ContinuousOn (fun u => (physicalPole (tentWindow T u) 1).re) (Set.Icc α β) := by
    have hEq : Set.EqOn (fun u => (physicalPole (tentWindow T u) 1).re)
        (fun u => Real.exp (u / 2) * (∫ x : ℝ, ((T / 2) * tent (T * x)) * Real.exp (x / 2))) (Set.Icc α β) := by
      intro u hu
      have hu1 : 1 / T ≤ u := hα1.trans hu.1
      dsimp only
      unfold physicalPole
      have hint : IntegrableOn (fun x : ℝ => (tentWindow T u x : ℂ) * Complex.exp ((1 - 1 / 2) * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
        (tentWindow_integrable hT u (1 - 1 / 2)).integrableOn
      have hri := integral_re hint
      change (∫ x in Set.Ioi (0 : ℝ), ((tentWindow T u x : ℂ) * Complex.exp ((1 - 1 / 2) * (x : ℂ))).re) =
          (∫ x in Set.Ioi (0 : ℝ), (tentWindow T u x : ℂ) * Complex.exp ((1 - 1 / 2) * (x : ℂ))).re at hri
      rw [← hri]
      have hre : (∫ x in Set.Ioi (0 : ℝ), ((tentWindow T u x : ℂ) * Complex.exp ((1 - 1 / 2) * (x : ℂ))).re) =
          ∫ x in Set.Ioi (0 : ℝ), ((T / 2) * tent (T * (x - u))) * Real.exp (x / 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hexp : Complex.exp (((1 : ℂ) - 1 / 2) * (x : ℂ)) = (Real.exp (x / 2) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re, tentWindow_pos hT hu1 hx.le]
      rw [hre]
      have hsupp : Function.support (fun x : ℝ => ((T / 2) * tent (T * (x - u))) * Real.exp (x / 2)) ⊆ Set.Ioi (0 : ℝ) := by
        intro x hx; by_contra hnot; have hx0 : x ≤ 0 := le_of_not_gt hnot
        apply hx
        have h1 : 1 ≤ |T * (x - u)| := by
          rw [abs_mul, abs_of_pos hT, abs_of_nonpos (by linarith)]
          have := mul_le_mul_of_nonneg_left (show 1 / T ≤ -(x - u) by linarith) hT.le
          rwa [mul_one_div_cancel hT.ne'] at this
        simp [tent_zero h1]
      rw [← integral_indicator measurableSet_Ioi, Set.indicator_eq_self.mpr hsupp]
      have hsh : (∫ x : ℝ, ((T / 2) * tent (T * (x - u))) * Real.exp (x / 2)) =
          ∫ x : ℝ, ((T / 2) * tent (T * x)) * Real.exp ((x + u) / 2) := by
        simpa [add_sub_cancel_right] using
          (integral_add_right_eq_self (fun x : ℝ => ((T / 2) * tent (T * (x - u))) * Real.exp (x / 2)) u).symm
      rw [hsh]
      have hfac : (fun x : ℝ => ((T / 2) * tent (T * x)) * Real.exp ((x + u) / 2)) =
          fun x => Real.exp (u / 2) * (((T / 2) * tent (T * x)) * Real.exp (x / 2)) := by
        ext x; rw [add_div, Real.exp_add]; ring
      rw [hfac, integral_const_mul]
    exact ((Real.continuous_exp.comp (continuous_id.div_const 2)).mul continuous_const).continuousOn.congr hEq
  have hP_int : IntervalIntegrable (fun u => (physicalPole (tentWindow T u) 1).re) volume α β :=
    hP_cont.intervalIntegrable_of_Icc hαβ
  have hPrime_int : IntervalIntegrable (primeWave T) volume α β :=
    (primeWave_continuousOn hT hα1).intervalIntegrable_of_Icc hαβ
  have hSpec_int : IntervalIntegrable (spectrum Z T) volume α β :=
    (spectrum_cont hW).intervalIntegrable α β
  have hTriv_eq : Set.EqOn (fun u => (trivialWave T u).re)
      (fun u => (physicalPole (tentWindow T u) 1).re - primeWave T u - (1 / 2) * spectrum Z T u) (Set.Icc α β) := by
    intro u hu
    have hcs := compare_spec Z hRH hT (hα1.trans hu.1)
    linarith
  have hTriv_int : IntervalIntegrable (fun u => (trivialWave T u).re) volume α β := by
    have hcomb := (hP_int.sub hPrime_int).sub (hSpec_int.const_mul (1 / 2))
    exact hcomb.congr fun u hu => (hTriv_eq (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hαβ] at hu))).symm
  exact ⟨hP_int, hTriv_int⟩

/-- Integral of `(1 / 2) * exp (u / 2)` over `α..β` is `exp (β / 2) - exp (α / 2)`. -/
lemma integral_half_exp_half (α β : ℝ) :
    (∫ u in α..β, (1 / 2 : ℝ) * Real.exp (u / 2)) = Real.exp (β / 2) - Real.exp (α / 2) := by
  have hD : ∀ u : ℝ, HasDerivAt (fun x : ℝ => Real.exp (x / 2)) ((1 / 2 : ℝ) * Real.exp (u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) u := (hasDerivAt_id u).div_const 2
    simpa [mul_comm] using h1.exp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).intervalIntegrable α β)

/-- Term-by-term integration of `spectrum Z T` on any compact interval `[α, β]`. -/
theorem integral_spectrum_eq_tsum (Z : ZetaZeroEnumeration) {T α β : ℝ}
    (hW : Summable (W Z T)) (hαβ : α ≤ β) :
    (∫ u in α..β, spectrum Z T u) =
      ∑' k : ℕ, W Z T k * (∫ u in α..β, Real.cos ((Z.zero k).im * u)) := by
  rw [intervalIntegral.integral_of_le hαβ]
  let F : ℕ → ℝ → ℝ := fun m u => ∑ k ∈ range m, wave Z T k u
  let B : ℝ := ∑' k, W Z T k
  have hB_int : IntegrableOn (fun _ : ℝ => B) (Set.Ioc α β) volume := continuous_const.integrableOn_Ioc
  have hFm_int : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Set.Ioc α β)) := fun m =>
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hbd : ∀ m, ∀ᵐ u ∂(volume.restrict (Set.Ioc α β)), ‖F m u‖ ≤ B := fun m =>
    Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact wavePart_abs hW (range m) u
  have hlim : ∀ᵐ u ∂(volume.restrict (Set.Ioc α β)), Tendsto (fun m => F m u) atTop (𝓝 (spectrum Z T u)) :=
    Filter.Eventually.of_forall fun u => (wave_summable hW u).hasSum.tendsto_sum_nat
  have hT1 : Tendsto (fun m => ∫ u in Set.Ioc α β, F m u) atTop (𝓝 (∫ u in Set.Ioc α β, spectrum Z T u)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) hFm_int hB_int hbd hlim
  have hFm_eq : ∀ m, (∫ u in Set.Ioc α β, F m u) =
      ∑ k ∈ range m, W Z T k * (∫ u in α..β, Real.cos ((Z.zero k).im * u)) := by
    intro m
    dsimp only [F]
    have hcont : ∀ k : ℕ, Continuous (wave Z T k) := fun k =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [integral_finsetSum _ fun k _ => (hcont k).integrableOn_Ioc]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [wave]
    rw [integral_const_mul, intervalIntegral.integral_of_le hαβ]
  have hsum : Summable (fun k : ℕ => W Z T k * (∫ u in α..β, Real.cos ((Z.zero k).im * u))) := by
    refine Summable.of_norm_bounded (hW.mul_right (β - α)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W_nonneg Z T k)]
    refine mul_le_mul_of_nonneg_left ?_ (W_nonneg Z T k)
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hαβ (f := fun u => Real.cos ((Z.zero k).im * u))
    have h2 : (∫ u in α..β, |Real.cos ((Z.zero k).im * u)|) ≤ ∫ _ in α..β, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hαβ
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs.intervalIntegrable α β)
        (continuous_const.intervalIntegrable α β) fun u _ => Real.abs_cos_le_one _
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
    exact h1.trans h2
  have hT2 : Tendsto (fun m => ∫ u in Set.Ioc α β, F m u) atTop
      (𝓝 (∑' k : ℕ, W Z T k * (∫ u in α..β, Real.cos ((Z.zero k).im * u)))) := by
    simp_rw [hFm_eq]; exact hsum.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hT1 hT2

/-- Elementary bound on `|∫ u in α..β, spectrum Z T u|`. -/
lemma abs_integral_spectrum_le (Z : ZetaZeroEnumeration) {T α β : ℝ}
    (hW : Summable (W Z T)) (hαβ : α ≤ β) :
    |∫ u in α..β, spectrum Z T u| ≤ (β - α) * ∑' k, W Z T k := by
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hαβ (f := spectrum Z T)
  have h2 : (∫ u in α..β, |spectrum Z T u|) ≤ ∫ _ in α..β, (∑' k, W Z T k) :=
    intervalIntegral.integral_mono_on hαβ
      ((spectrum_cont hW).abs.intervalIntegrable α β)
      (continuous_const.intervalIntegrable α β) fun u _ => spectrum_abs hW u
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  exact h1.trans h2

/-- **Shared Master Integrated Explicit Formula (Lower Bound)** for `∑_{k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊} Λ k / √k`. -/
theorem integrated_explicit_lower (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {T a b : ℝ} (hT : 0 < T) (hW : Summable (W Z T))
    (ha : 1 ≤ a) (hab : a ≤ b)
    (hα : 2 / T ≤ Real.log a + 1 / T) (hαβ : Real.log a + 1 / T ≤ Real.log b - 1 / T) :
    2 * (Real.sqrt b * Real.exp (-1 / T) - Real.sqrt a) -
      2 * ((Real.log b - Real.log a) / (Real.log a + 1 / T)) -
      (∫ u in (Real.log a + 1 / T)..(Real.log b - 1 / T), spectrum Z T u) ≤
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / Real.sqrt k := by
  set α := Real.log a + 1 / T
  set β := Real.log b - 1 / T
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hα1 : 1 / T ≤ α := le_trans (div_le_div_of_nonneg_right (by norm_num) hT.le) hα
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hα
  obtain ⟨hP_int, hTriv_int⟩ := pole_and_trivial_intervalIntegrable hRH hT hα hαβ hW
  have hPrime_int : IntervalIntegrable (primeWave T) volume α β :=
    (primeWave_continuousOn hT hα1).intervalIntegrable_of_Icc hαβ
  have hSpec_int : IntervalIntegrable (spectrum Z T) volume α β :=
    (spectrum_cont hW).intervalIntegrable α β
  -- 1. Integrate `compare_spec` over `α..β`
  have hid : (∫ u in α..β, spectrum Z T u) =
      2 * ((∫ u in α..β, (physicalPole (tentWindow T u) 1).re) -
           (∫ u in α..β, primeWave T u) -
           (∫ u in α..β, (trivialWave T u).re)) := by
    have hcongr : (∫ u in α..β, spectrum Z T u) =
        ∫ u in α..β, 2 * ((physicalPole (tentWindow T u) 1).re - primeWave T u - (trivialWave T u).re) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hαβ] at hu
      exact compare_spec Z hRH hT (hα1.trans hu.1)
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hP_int.sub hPrime_int) hTriv_int,
      intervalIntegral.integral_sub hP_int hPrime_int]
  -- 2. Upper bound `∫ u in α..β, primeWave T u` by `(1/2) * ∑_{k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊} Λ k / √k`
  have hPrime_le : 2 * (∫ u in α..β, primeWave T u) ≤ ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / Real.sqrt k := by
    let M := ⌊b⌋₊
    have hM : ∀ u ∈ Set.Icc α β, Real.exp (u + 1 / T) ≤ (M : ℝ) + 1 := by
      intro u hu
      have h1 : u + 1 / T ≤ Real.log b := by linarith [hu.2]
      exact ((Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log hb0)).trans (Nat.lt_floor_add_one b).le
    have hsum_eq : (∫ u in α..β, primeWave T u) = ∑ k ∈ Icc 1 M, ∫ u in α..β, pulse T u k := by
      have h1 : (∫ u in α..β, primeWave T u) = ∫ u in α..β, ∑ k ∈ Icc 1 M, pulse T u k :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le hαβ] at hu; exact primeWave_eq_sum hT (hα1.trans hu.1) (hM u hu)
      rw [h1, intervalIntegral.integral_finsetSum fun k _ => (pulse_cont T k).intervalIntegrable α β]
    rw [hsum_eq]
    have hsub : Ioc ⌊a⌋₊ ⌊b⌋₊ ⊆ Icc 1 M := by
      intro k hk; simp only [mem_Ioc, mem_Icc, M] at hk ⊢; exact ⟨by omega, hk.2⟩
    have hsplit : (∑ k ∈ Icc 1 M, ∫ u in α..β, pulse T u k) =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ∫ u in α..β, pulse T u k := by
      symm; refine sum_subset hsub fun k hk hnot => ?_
      have hk_le : k ≤ ⌊a⌋₊ := by
        simp only [mem_Icc, mem_Ioc, M, not_and] at hk hnot ⊢; exact by
          by_contra hgt; exact hnot (by omega) hk.2
      have hk_le_a : (k : ℝ) ≤ a := (Nat.le_floor_iff ha0.le).mp hk_le
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      have hlog_le : Real.log (k : ℝ) ≤ α - 1 / T := by
        dsimp only [α]; linarith [Real.log_le_log hk0 hk_le_a]
      dsimp only [pulse]
      rw [intervalIntegral.integral_const_mul, integral_tent_shift_eq_zero hT hαβ (Or.inl hlog_le), mul_zero]
    rw [hsplit, mul_sum]
    refine sum_le_sum fun k _ => ?_
    dsimp only [pulse]
    rw [intervalIntegral.integral_const_mul]
    have hbd := (integral_tent_shift_bounds (x := Real.log (k : ℝ)) hT hαβ).2
    have hnn : 0 ≤ Λ k / Real.sqrt k := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    nlinarith
  -- 3. Lower bound `∫ u in α..β, (physicalPole (tentWindow T u) 1).re`
  have hPole_ge : Real.sqrt b * Real.exp (-1 / T) - Real.sqrt a ≤
      ∫ u in α..β, (physicalPole (tentWindow T u) 1).re := by
    have h1 : (∫ u in α..β, (1 / 2 : ℝ) * Real.exp ((u - 1 / T) / 2)) ≤
        ∫ u in α..β, (physicalPole (tentWindow T u) 1).re :=
      intervalIntegral.integral_mono_on hαβ
        ((continuous_const.mul (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const 2))).intervalIntegrable α β)
        hP_int fun u hu => (physicalPole_one_bounds hT (hα1.trans hu.1)).1
    have heval : (∫ u in α..β, (1 / 2 : ℝ) * Real.exp ((u - 1 / T) / 2)) =
        Real.sqrt b * Real.exp (-1 / T) - Real.sqrt a := by
      have hfac : (fun u : ℝ => (1 / 2 : ℝ) * Real.exp ((u - 1 / T) / 2)) =
          fun u => Real.exp (-(1 / (2 * T))) * ((1 / 2 : ℝ) * Real.exp (u / 2)) := by
        ext u; rw [show (u - 1 / T) / 2 = -(1 / (2 * T)) + u / 2 by ring, Real.exp_add]; ring
      rw [hfac, intervalIntegral.integral_const_mul, integral_half_exp_half]
      have hsq_b : Real.exp (Real.log b / 2) = Real.sqrt b := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb0]; congr 1; ring
      have hsq_a : Real.exp (Real.log a / 2) = Real.sqrt a := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha0]; congr 1; ring
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      have hb_exp : -(1 / (2 * T)) + β / 2 = Real.log b / 2 + (-1 / T) := by dsimp only [β]; ring
      have ha_exp : -(1 / (2 * T)) + α / 2 = Real.log a / 2 := by dsimp only [α]; ring
      rw [hb_exp, ha_exp, Real.exp_add, hsq_b, hsq_a]
    linarith
  -- 4. Upper bound `∫ u in α..β, (trivialWave T u).re`
  have hTriv_le : (∫ u in α..β, (trivialWave T u).re) ≤ (Real.log b - Real.log a) / α := by
    have h1 : (∫ u in α..β, (trivialWave T u).re) ≤ ∫ _ in α..β, (1 / α) :=
      intervalIntegral.integral_mono_on hαβ hTriv_int (continuous_const.intervalIntegrable α β) fun u hu => by
        have htb := trivial_bound hT (hα.trans hu.1)
        have hre := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans htb)
        exact hre.trans (one_div_le_one_div_of_le hαpos hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : β - α ≤ Real.log b - Real.log a := by dsimp only [α, β]; linarith [show 0 < 1 / T by positivity]
    have h2 : (β - α) * (1 / α) ≤ (Real.log b - Real.log a) / α := by
      rw [show (Real.log b - Real.log a) / α = (Real.log b - Real.log a) * (1 / α) by ring]
      exact mul_le_mul_of_nonneg_right hlen (by positivity)
    exact h1.trans h2
  linarith

/-- **Shared Master Integrated Explicit Formula (Upper Bound)** for `∑_{k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊} Λ k / √k`. -/
theorem integrated_explicit_upper (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis)
    {T a b : ℝ} (hT : 0 < T) (hW : Summable (W Z T))
    (ha : 1 ≤ a) (hab : a ≤ b) (hα : 2 / T ≤ Real.log a - 1 / T) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / Real.sqrt k ≤
    2 * (Real.sqrt b * Real.exp (1 / T) - Real.sqrt a) +
      2 * ((Real.log b - Real.log a + 2 / T) / (Real.log a - 1 / T)) -
      (∫ u in (Real.log a - 1 / T)..(Real.log b + 1 / T), spectrum Z T u) := by
  set α := Real.log a - 1 / T
  set β := Real.log b + 1 / T
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hαβ : α ≤ β := by dsimp only [α, β]; linarith [show 0 < 1 / T by positivity]
  have hα1 : 1 / T ≤ α := le_trans (div_le_div_of_nonneg_right (by norm_num) hT.le) hα
  have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hα
  obtain ⟨hP_int, hTriv_int⟩ := pole_and_trivial_intervalIntegrable hRH hT hα hαβ hW
  have hPrime_int : IntervalIntegrable (primeWave T) volume α β :=
    (primeWave_continuousOn hT hα1).intervalIntegrable_of_Icc hαβ
  have hSpec_int : IntervalIntegrable (spectrum Z T) volume α β :=
    (spectrum_cont hW).intervalIntegrable α β
  have hid : (∫ u in α..β, spectrum Z T u) =
      2 * ((∫ u in α..β, (physicalPole (tentWindow T u) 1).re) -
           (∫ u in α..β, primeWave T u) -
           (∫ u in α..β, (trivialWave T u).re)) := by
    have hcongr : (∫ u in α..β, spectrum Z T u) =
        ∫ u in α..β, 2 * ((physicalPole (tentWindow T u) 1).re - primeWave T u - (trivialWave T u).re) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hαβ] at hu
      exact compare_spec Z hRH hT (hα1.trans hu.1)
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hP_int.sub hPrime_int) hTriv_int,
      intervalIntegral.integral_sub hP_int hPrime_int]
  -- Lower bound `2 * ∫ u in α..β, primeWave T u` by `∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / √k`
  have hPrime_ge : ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / Real.sqrt k ≤ 2 * (∫ u in α..β, primeWave T u) := by
    let M := max ⌊b⌋₊ ⌊Real.exp (β + 1 / T)⌋₊
    have hM : ∀ u ∈ Set.Icc α β, Real.exp (u + 1 / T) ≤ (M : ℝ) + 1 := by
      intro u hu
      have h1 : Real.exp (u + 1 / T) ≤ Real.exp (β + 1 / T) := Real.exp_le_exp.mpr (by linarith [hu.2])
      have h2 : Real.exp (β + 1 / T) ≤ (⌊Real.exp (β + 1 / T)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      have h3 : (⌊Real.exp (β + 1 / T)⌋₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    have hsum_eq : (∫ u in α..β, primeWave T u) = ∑ k ∈ Icc 1 M, ∫ u in α..β, pulse T u k := by
      have h1 : (∫ u in α..β, primeWave T u) = ∫ u in α..β, ∑ k ∈ Icc 1 M, pulse T u k :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le hαβ] at hu; exact primeWave_eq_sum hT (hα1.trans hu.1) (hM u hu)
      rw [h1, intervalIntegral.integral_finsetSum fun k _ => (pulse_cont T k).intervalIntegrable α β]
    rw [hsum_eq, mul_sum]
    have hsub : Ioc ⌊a⌋₊ ⌊b⌋₊ ⊆ Icc 1 M := by
      intro k hk; simp only [mem_Ioc, mem_Icc, M] at hk ⊢; exact ⟨by omega, le_trans hk.2 (le_max_left _ _)⟩
    have hstep1 : (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / Real.sqrt k) =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, 2 * (∫ u in α..β, pulse T u k) := by
      refine sum_congr rfl fun k hk => ?_
      have hk1 : a < (k : ℝ) := (Nat.floor_lt ha0.le).mp (mem_Ioc.mp hk).1
      have hk2 : (k : ℝ) ≤ b := (Nat.le_floor_iff hb0.le).mp (mem_Ioc.mp hk).2
      have hlo : α + 1 / T ≤ Real.log (k : ℝ) := by dsimp only [α]; linarith [Real.log_le_log ha0 hk1.le]
      have hhi : Real.log (k : ℝ) ≤ β - 1 / T := by dsimp only [β]; linarith [Real.log_le_log (lt_trans ha0 hk1) hk2]
      dsimp only [pulse]
      rw [intervalIntegral.integral_const_mul, integral_tent_shift_eq_half hT hlo hhi]; ring
    rw [hstep1]
    refine sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
    dsimp only [pulse]; rw [intervalIntegral.integral_const_mul]
    have hnn := (integral_tent_shift_bounds (x := Real.log (k : ℝ)) hT hαβ).1
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) hnn)
  -- Upper bound `∫ u in α..β, (physicalPole (tentWindow T u) 1).re`
  have hPole_le : (∫ u in α..β, (physicalPole (tentWindow T u) 1).re) ≤
      Real.sqrt b * Real.exp (1 / T) - Real.sqrt a := by
    have h1 : (∫ u in α..β, (physicalPole (tentWindow T u) 1).re) ≤
        ∫ u in α..β, (1 / 2 : ℝ) * Real.exp ((u + 1 / T) / 2) :=
      intervalIntegral.integral_mono_on hαβ hP_int
        ((continuous_const.mul (Real.continuous_exp.comp ((continuous_id.add continuous_const).div_const 2))).intervalIntegrable α β)
        fun u hu => (physicalPole_one_bounds hT (hα1.trans hu.1)).2
    have heval : (∫ u in α..β, (1 / 2 : ℝ) * Real.exp ((u + 1 / T) / 2)) =
        Real.sqrt b * Real.exp (1 / T) - Real.sqrt a := by
      have hfac : (fun u : ℝ => (1 / 2 : ℝ) * Real.exp ((u + 1 / T) / 2)) =
          fun u => Real.exp (1 / (2 * T)) * ((1 / 2 : ℝ) * Real.exp (u / 2)) := by
        ext u; rw [show (u + 1 / T) / 2 = 1 / (2 * T) + u / 2 by ring, Real.exp_add]; ring
      rw [hfac, intervalIntegral.integral_const_mul, integral_half_exp_half]
      have hsq_b : Real.exp (Real.log b / 2) = Real.sqrt b := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb0]; congr 1; ring
      have hsq_a : Real.exp (Real.log a / 2) = Real.sqrt a := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha0]; congr 1; ring
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      have hb_exp : 1 / (2 * T) + β / 2 = Real.log b / 2 + (1 / T) := by dsimp only [β]; ring
      have ha_exp : 1 / (2 * T) + α / 2 = Real.log a / 2 := by dsimp only [α]; ring
      rw [hb_exp, ha_exp, Real.exp_add, hsq_b, hsq_a]
    linarith
  -- Lower bound `∫ u in α..β, (trivialWave T u).re`
  have hTriv_ge : -((Real.log b - Real.log a + 2 / T) / α) ≤ ∫ u in α..β, (trivialWave T u).re := by
    have h1 : (∫ _ in α..β, -(1 / α)) ≤ ∫ u in α..β, (trivialWave T u).re :=
      intervalIntegral.integral_mono_on hαβ (continuous_const.intervalIntegrable α β) hTriv_int fun u hu => by
        have htb := trivial_bound hT (hα.trans hu.1)
        have habs := (Complex.abs_re_le_norm _).trans (htb.trans (one_div_le_one_div_of_le hαpos hu.1))
        linarith [(abs_le.mp habs).1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : β - α = Real.log b - Real.log a + 2 / T := by dsimp only [α, β]; ring
    rw [hlen] at h1
    linarith [show (Real.log b - Real.log a + 2 / T) * -(1 / α) = -((Real.log b - Real.log a + 2 / T) / α) by ring]
  linarith

/-! ### 2. Prime-Power Bound and Prime Band Definition -/

/-- Sum of `Λ k` over non-primes `k ∈ Icc 1 M` is at most `18 * √M`. -/
lemma sum_nonprime_vonMangoldt_le (M : ℕ) :
    (∑ k ∈ (Icc 1 M).filter (fun k => ¬ k.Prime), Λ k) ≤ 18 * Real.sqrt (M : ℝ) := by
  have hpsi : Chebyshev.psi (M : ℝ) = ∑ k ∈ Icc 1 M, Λ k := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast]
  have htheta : Chebyshev.theta (M : ℝ) = ∑ k ∈ (Icc 1 M).filter Nat.Prime, Λ k := by
    rw [theta_eq_sum_Icc, Nat.floor_natCast]
    refine sum_congr rfl fun p hp => ?_
    exact (ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 M) Nat.Prime (fun k => Λ k)
  have hdiff : (∑ k ∈ (Icc 1 M).filter (fun k => ¬ k.Prime), Λ k) =
      Chebyshev.psi (M : ℝ) - Chebyshev.theta (M : ℝ) := by linarith
  rw [hdiff]
  have hbd := (abs_le.mp (abs_psi_sub_theta_le_mul_sqrt (M : ℝ))).2
  have hlog4 : Real.log 4 ≤ 2 := by
    have h1 := Real.log_two_lt_d9
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have hsqrt : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- Prime indices `i ∈ Icc 1 (N05 n)` such that `N05 n + i` is prime. -/
def primeSet (n : ℕ) : Finset ℕ := (Icc 1 (N05 n)).filter (fun i => (N05 n + i).Prime)

lemma primeSet_sub (n : ℕ) : primeSet n ⊆ Icc 1 (N05 n) := filter_subset _ _

/-! ### 3. Prime One-Sided `L²` Bounds (`errDef` and `errSur`) from `W01` -/

lemma primeSet_errDef_errSur (hRH : RiemannHypothesis) :
    ∃ C_def C_sur : ℝ, 0 < C_def ∧ 0 < C_sur ∧
    ∀ n : ℕ, 10 ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ N05 n →
      errDef (uBool (primeSet n)) (1 / Real.log (2 * (N05 n : ℝ))) (N05 n) m ≤
        C_def * (m : ℝ) * (N05 n : ℝ) ∧
      errSur (uBool (primeSet n)) (1 / L05 n) (N05 n) m ≤
        C_sur * (m : ℝ) * (N05 n : ℝ) := by
  obtain ⟨C_W, hCW_pos, hW01⟩ := Conjectures.TriangleLogSaving.W01 hRH
  refine ⟨24 * C_W + 1296, 12 * C_W, by positivity, by positivity, fun n hn m hm1 hmN => ?_⟩
  set N := N05 n
  have hNpos : 0 < N := N05_pos n
  have hN_ge : 16 ≤ N := by
    have : 2 ^ 4 ≤ 2 ^ (20 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [N, N05] using this
  have hN_ge_R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have hLlo : (1 : ℝ) ≤ L05 n := by
    have h1 := (L05_bounds hn).1
    have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hLpos : 0 < L05 n := by linarith
  have hlog2N_ge : L05 n ≤ Real.log (2 * (N : ℝ)) := by
    unfold L05; exact Real.log_le_log (by exact_mod_cast hNpos) (by linarith)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := lt_of_lt_of_le hLpos hlog2N_ge
  let M := 2 * N + 1
  have hM16 : 16 ≤ M := by omega
  have hW := (hW01 M hM16).1 m hm1 (by omega)
  let DΛ : ℕ → ℝ := fun x => ∑ a ∈ Ioc (N + x - m) (N + x), (Λ a - 1)
  let Epp : ℕ → ℝ := fun x => ∑ a ∈ (Ioc (N + x - m) (N + x)).filter (fun a => ¬ a.Prime), Λ a
  -- 1. Bound `∑ x ∈ Icc m N, (DΛ x)^2 ≤ 12 * C_W * m * N * (L05 n)^2`
  have hD_sq : (∑ x ∈ Icc m N, (DΛ x) ^ 2) ≤ 12 * C_W * (m : ℝ) * (N : ℝ) * (L05 n) ^ 2 := by
    have hinj : (∑ x ∈ Icc m N, (DΛ x) ^ 2) ≤ ∑ y ∈ Ico 1 M, (∑ a ∈ Ioc (y - m) y, (Λ a - 1)) ^ 2 := by
      have hsh : (∑ x ∈ Icc m N, (DΛ x) ^ 2) =
          ∑ y ∈ (Icc m N).image (fun x => N + x), (∑ a ∈ Ioc (y - m) y, (Λ a - 1)) ^ 2 := by
        rw [sum_image fun _ _ _ _ h => by omega]
      rw [hsh]
      refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [mem_Icc, mem_Ico, M] at hx ⊢; omega
    have hlog_ratio : Real.log (2 * (M : ℝ) / (m : ℝ)) ≤ 2 * L05 n := by
      have h1 : 2 * (M : ℝ) / (m : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hM_le : (M : ℝ) ≤ 3 * (N : ℝ) := by dsimp only [M]; push_cast; linarith
        calc
          2 * (M : ℝ) / (m : ℝ) ≤ 2 * (M : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hmR
          _ = 2 * (M : ℝ) := div_one _
          _ ≤ 6 * (N : ℝ) := by linarith
          _ ≤ (N : ℝ) ^ 2 := by nlinarith
      have h2 : Real.log (2 * (M : ℝ) / (m : ℝ)) ≤ Real.log ((N : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2; simpa [L05, N] using h2
    have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ) / (m : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div (by exact_mod_cast hm1 : (0 : ℝ) < m)]
      have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : m ≤ M)
      linarith
    have hM_le : (M : ℝ) ≤ 3 * (N : ℝ) := by dsimp only [M]; push_cast; linarith
    calc
      (∑ x ∈ Icc m N, (DΛ x) ^ 2)
        ≤ C_W * (m : ℝ) * (M : ℝ) * (Real.log (2 * (M : ℝ) / (m : ℝ))) ^ 2 := hinj.trans hW
      _ ≤ C_W * (m : ℝ) * (3 * (N : ℝ)) * (2 * L05 n) ^ 2 := by
            gcongr
      _ = 12 * C_W * (m : ℝ) * (N : ℝ) * (L05 n) ^ 2 := by ring
  -- 2. Bound `∑ x ∈ Icc m N, (Epp x)^2 ≤ 648 * m * N`
  have hEpp_sq : (∑ x ∈ Icc m N, (Epp x) ^ 2) ≤ 648 * (m : ℝ) * (N : ℝ) := by
    have htot := sum_nonprime_vonMangoldt_le (2 * N)
    have hmax : ∀ x ∈ Icc m N, 0 ≤ Epp x ∧ Epp x ≤ 18 * Real.sqrt ((2 * N : ℕ) : ℝ) := by
      intro x hx
      constructor
      · exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      · have hsub : (Ioc (N + x - m) (N + x)).filter (fun a => ¬ a.Prime) ⊆
            (Icc 1 (2 * N)).filter (fun a => ¬ a.Prime) := by
          intro a ha; simp only [mem_filter, mem_Ioc, mem_Icc] at ha hx ⊢; exact ⟨⟨by omega, by omega⟩, ha.2⟩
        exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans htot
    have hsum1 : (∑ x ∈ Icc m N, Epp x) ≤ (m : ℝ) * (18 * Real.sqrt ((2 * N : ℕ) : ℝ)) := by
      have hrew : (∑ x ∈ Icc m N, Epp x) =
          ∑ x ∈ Icc m N, ∑ a ∈ (Icc 1 (2 * N)).filter (fun a => ¬ a.Prime),
            if a ∈ Ioc (N + x - m) (N + x) then Λ a else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
        ext a; simp only [mem_filter, mem_Ioc, mem_Icc] at hx ⊢
        constructor
        · rintro ⟨⟨h1, h2⟩, hnp⟩; exact ⟨⟨⟨by omega, by omega⟩, hnp⟩, h1, h2⟩
        · rintro ⟨⟨_, hnp⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hnp⟩
      rw [hrew, sum_comm]
      have hinner : ∀ a ∈ (Icc 1 (2 * N)).filter (fun a => ¬ a.Prime),
          (∑ x ∈ Icc m N, if a ∈ Ioc (N + x - m) (N + x) then Λ a else 0) ≤ (m : ℝ) * Λ a := by
        intro a _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ ArithmeticFunction.vonMangoldt_nonneg
        have hsub : (Icc m N).filter (fun x => a ∈ Ioc (N + x - m) (N + x)) ⊆ Ico (a - N) (a - N + m) := by
          intro x hx; simp only [mem_filter, mem_Icc, mem_Ioc, mem_Ico] at hx ⊢; omega
        have hcard : ((Icc m N).filter (fun x => a ∈ Ioc (N + x - m) (N + x))).card ≤ m :=
          (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        exact_mod_cast hcard
      exact (sum_le_sum hinner).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _))
    calc
      (∑ x ∈ Icc m N, (Epp x) ^ 2)
        ≤ ∑ x ∈ Icc m N, (18 * Real.sqrt ((2 * N : ℕ) : ℝ)) * Epp x :=
            sum_le_sum fun x hx => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (hmax x hx).2 (hmax x hx).1
      _ = (18 * Real.sqrt ((2 * N : ℕ) : ℝ)) * ∑ x ∈ Icc m N, Epp x := (mul_sum _ _ _).symm
      _ ≤ (18 * Real.sqrt ((2 * N : ℕ) : ℝ)) * ((m : ℝ) * (18 * Real.sqrt ((2 * N : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 324 * (m : ℝ) * (Real.sqrt ((2 * N : ℕ) : ℝ)) ^ 2 := by ring
      _ = 648 * (m : ℝ) * (N : ℝ) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  -- 3. Pointwise relation between `cnt(x)` and `DΛ(x), Epp(x)`
  have hrel : ∀ x ∈ Icc m N,
      let cnt := (((Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true)).card : ℝ)
      L05 n * cnt ≤ (m : ℝ) + DΛ x - Epp x ∧
      (m : ℝ) + DΛ x - Epp x ≤ Real.log (2 * (N : ℝ)) * cnt := by
    intro x hx cnt
    have hx1 : m ≤ x := (mem_Icc.mp hx).1
    have hx2 : x ≤ N := (mem_Icc.mp hx).2
    have hD_exp : (m : ℝ) + DΛ x - Epp x =
        ∑ a ∈ (Ioc (N + x - m) (N + x)).filter Nat.Prime, Λ a := by
      have hcard : ((Ioc (N + x - m) (N + x)).card : ℝ) = (m : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Ioc (N + x - m) (N + x)).card = m)
      have h1 : DΛ x = (∑ a ∈ Ioc (N + x - m) (N + x), Λ a) - (m : ℝ) := by
        dsimp only [DΛ]; rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard]
      have h2 := sum_filter_add_sum_filter_not (Ioc (N + x - m) (N + x)) Nat.Prime (fun a => Λ a)
      dsimp only [Epp]; linarith
    rw [hD_exp]
    have hbij : (∑ a ∈ (Ioc (N + x - m) (N + x)).filter Nat.Prime, Λ a) =
        ∑ i ∈ (Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true), Real.log ((N + i : ℕ) : ℝ) := by
      symm; refine sum_bij (fun i _ => N + i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_Ioc, uBool, primeSet, decide_eq_true_eq, mem_Icc] at hi ⊢
        exact ⟨⟨by omega, by omega⟩, hi.2.2⟩
      · intro _ _ _ _ heq; omega
      · intro a ha
        simp only [mem_filter, mem_Ioc] at ha
        refine ⟨a - N, ?_, by omega⟩
        simp only [mem_filter, mem_Ioc, uBool, primeSet, decide_eq_true_eq, mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ?_⟩⟩
        rw [Nat.add_sub_cancel' (by omega)]; exact ha.2
      · intro i hi
        have hp : (N + i).Prime := by
          simp only [mem_filter, uBool, primeSet, decide_eq_true_eq] at hi; exact hi.2.2
        exact (ArithmeticFunction.vonMangoldt_apply_prime hp).symm
    rw [hbij]
    constructor
    · calc
        L05 n * cnt = ∑ _i ∈ (Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true), L05 n := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ (Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true), Real.log ((N + i : ℕ) : ℝ) := by
            refine sum_le_sum fun i hi => ?_
            have hi' := (mem_Ioc.mp (mem_filter.mp hi).1)
            unfold L05; apply Real.log_le_log (by exact_mod_cast hNpos)
            exact_mod_cast (by omega : N ≤ N + i)
    · calc
        (∑ i ∈ (Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true), Real.log ((N + i : ℕ) : ℝ))
          ≤ ∑ _i ∈ (Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true), Real.log (2 * (N : ℝ)) := by
            refine sum_le_sum fun i hi => ?_
            have hi' := (mem_Ioc.mp (mem_filter.mp hi).1)
            apply Real.log_le_log (by exact_mod_cast (by omega : 0 < N + i))
            exact_mod_cast (by omega : N + i ≤ 2 * N)
        _ = Real.log (2 * (N : ℝ)) * cnt := by rw [sum_const, nsmul_eq_mul]; ring
  constructor
  · -- `errDef`
    unfold errDef
    have hpt : ∀ x ∈ Icc m N,
        (max 0 (1 / Real.log (2 * (N : ℝ)) * (m : ℝ) -
          (((Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true)).card : ℝ))) ^ 2 ≤
        2 * (DΛ x) ^ 2 / (L05 n) ^ 2 + 2 * (Epp x) ^ 2 := by
      intro x hx
      have hr := (hrel x hx).2
      have h1 : 1 / Real.log (2 * (N : ℝ)) * (m : ℝ) -
          (((Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true)).card : ℝ) ≤
          (-DΛ x + Epp x) / Real.log (2 * (N : ℝ)) := by
        rw [le_div_iff₀ hlog2N_pos]
        have hmul : (1 / Real.log (2 * (N : ℝ)) * (m : ℝ)) * Real.log (2 * (N : ℝ)) = (m : ℝ) := by
          field_simp [hlog2N_pos.ne']
        nlinarith
      have h2 : max 0 (1 / Real.log (2 * (N : ℝ)) * (m : ℝ) -
          (((Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true)).card : ℝ)) ≤
          (|DΛ x| + |Epp x|) / Real.log (2 * (N : ℝ)) := by
        apply max_le (by positivity)
        refine h1.trans (div_le_div_of_nonneg_right ?_ hlog2N_pos.le)
        linarith [neg_le_abs (DΛ x), le_abs_self (Epp x)]
      have hsq := pow_le_pow_left₀ (le_max_left _ _) h2 2
      rw [div_pow] at hsq
      have hnum : (|DΛ x| + |Epp x|) ^ 2 ≤ 2 * (DΛ x) ^ 2 + 2 * (Epp x) ^ 2 := by
        have := sq_nonneg (|DΛ x| - |Epp x|); nlinarith [sq_abs (DΛ x), sq_abs (Epp x)]
      have hden1 : (L05 n) ^ 2 ≤ (Real.log (2 * (N : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hLpos.le hlog2N_ge 2
      have hden2 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by nlinarith
      calc
        _ ≤ (2 * (DΛ x) ^ 2 + 2 * (Epp x) ^ 2) / (Real.log (2 * (N : ℝ))) ^ 2 :=
            hsq.trans (div_le_div_of_nonneg_right hnum (sq_nonneg _))
        _ = 2 * (DΛ x) ^ 2 / (Real.log (2 * (N : ℝ))) ^ 2 + 2 * (Epp x) ^ 2 / (Real.log (2 * (N : ℝ))) ^ 2 := by ring
        _ ≤ 2 * (DΛ x) ^ 2 / (L05 n) ^ 2 + 2 * (Epp x) ^ 2 := by
            apply add_le_add
            · exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hLpos) hden1
            · exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (Epp x)])
    calc
      _ ≤ ∑ x ∈ Icc m N, (2 * (DΛ x) ^ 2 / (L05 n) ^ 2 + 2 * (Epp x) ^ 2) := sum_le_sum hpt
      _ = 2 * (∑ x ∈ Icc m N, (DΛ x) ^ 2) / (L05 n) ^ 2 + 2 * ∑ x ∈ Icc m N, (Epp x) ^ 2 := by
            rw [sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum]
      _ ≤ 2 * (12 * C_W * (m : ℝ) * (N : ℝ) * (L05 n) ^ 2) / (L05 n) ^ 2 + 2 * (648 * (m : ℝ) * (N : ℝ)) := by
            apply add_le_add
            · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_sq (by norm_num)) (sq_nonneg _)
            · linarith
      _ = (24 * C_W + 1296) * (m : ℝ) * (N : ℝ) := by field_simp [hLpos.ne']; ring
  · -- `errSur`
    unfold errSur
    have hpt : ∀ x ∈ Icc m N,
        (max 0 ((((Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true)).card : ℝ) -
          1 / L05 n * (m : ℝ))) ^ 2 ≤ (DΛ x) ^ 2 / (L05 n) ^ 2 := by
      intro x hx
      have hr := (hrel x hx).1
      have hEpp_nn : 0 ≤ Epp x := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have h1 : (((Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true)).card : ℝ) -
          1 / L05 n * (m : ℝ) ≤ DΛ x / L05 n := by
        rw [le_div_iff₀ hLpos]
        have hmul : (1 / L05 n * (m : ℝ)) * L05 n = (m : ℝ) := by field_simp [hLpos.ne']
        nlinarith
      have h2 : max 0 ((((Ioc (x - m) x).filter (fun i => uBool (primeSet n) i = true)).card : ℝ) -
          1 / L05 n * (m : ℝ)) ≤ |DΛ x| / L05 n :=
        max_le (by positivity) (h1.trans (div_le_div_of_nonneg_right (le_abs_self _) hLpos.le))
      have hsq := pow_le_pow_left₀ (le_max_left _ _) h2 2
      rwa [div_pow, sq_abs] at hsq
    calc
      _ ≤ ∑ x ∈ Icc m N, (DΛ x) ^ 2 / (L05 n) ^ 2 := sum_le_sum hpt
      _ = (∑ x ∈ Icc m N, (DΛ x) ^ 2) / (L05 n) ^ 2 := (sum_div ..).symm
      _ ≤ (12 * C_W * (m : ℝ) * (N : ℝ) * (L05 n) ^ 2) / (L05 n) ^ 2 :=
            div_le_div_of_nonneg_right hD_sq (sq_nonneg _)
      _ = 12 * C_W * (m : ℝ) * (N : ℝ) := by field_simp [hLpos.ne']

/-! ### 4. Prime Short-Interval Gap Bound from `integrated_explicit_lower` -/

lemma primeSet_gap (hRH : RiemannHypothesis) :
    ∃ C_g : ℝ, 1 ≤ C_g ∧ ∃ n₁ : ℕ, 20 ≤ n₁ ∧
    ∀ n : ℕ, n₁ ≤ n →
      let r_max := 200 * ⌈C_g * (2 : ℝ) ^ (10 * n) * L05 n⌉₊
      (40 : ℝ) * L05 n ≤ (r_max : ℝ) ∧
      ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
        (19 / 20 : ℝ) / L05 n * (r : ℝ) ≤ ((primeSet n ∩ Ioc (u - r) u).card : ℝ) := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨C_W, hCW_pos, hWbd⟩ := weight_bound Z hRH
  set C_2 : ℝ := 1000 * C_W + 60
  set C_g : ℝ := max 1 (200 * C_2)
  have hCg1 : 1 ≤ C_g := le_max_left _ _
  have hC2_pos : 0 < C_2 := by positivity
  -- Choose `n₁` large enough so `⌈C_g * 2^(10*n) * L05 n⌉₊ ≤ N05 n / 200` and `L05 n ≥ 200`.
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, 20 ≤ n₁ ∧ ∀ n, n₁ ≤ n →
      200 * (C_g * (2 : ℝ) ^ (10 * n) * L05 n + 1) ≤ (N05 n : ℝ) := by
    -- Since `L05 n ≤ 20 * n` and `N05 n = 2^(20*n)`, we just need `200 * (C_g * 20 * n + 1) ≤ 2^(10*n)`!
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (4000 * C_g + 200)
    refine ⟨max 20 n₀, le_max_left _ _, fun n hn => ?_⟩
    have hn20 : 20 ≤ n := le_trans (le_max_left _ _) hn
    have hLhi := (L05_bounds (by omega : 10 ≤ n)).2
    have h2n : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (10 * n) := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 2
      rw [← pow_mul] at h2
      have h3 : (2 : ℝ) ^ (n * 2) ≤ (2 : ℝ) ^ (10 * n) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n * 2 ≤ 10 * n)
      exact h2.trans h3
    have hn_gt : 4000 * C_g + 200 ≤ (n : ℝ) := by
      have : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      linarith
    have hpow20 : (N05 n : ℝ) = (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) := by
      unfold N05; push_cast; rw [← pow_add]; congr 1; omega
    have h1 : 200 * (C_g * (2 : ℝ) ^ (10 * n) * L05 n + 1) ≤ (4000 * C_g + 200) * (n : ℝ) * (2 : ℝ) ^ (10 * n) := by
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * n) := one_le_pow₀ (by norm_num)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hstep : C_g * (2 : ℝ) ^ (10 * n) * L05 n ≤ 20 * C_g * (n : ℝ) * (2 : ℝ) ^ (10 * n) := by
        have := mul_le_mul_of_nonneg_left hLhi (by positivity : 0 ≤ C_g * (2 : ℝ) ^ (10 * n))
        linarith
      nlinarith
    calc
      200 * (C_g * (2 : ℝ) ^ (10 * n) * L05 n + 1)
        ≤ (4000 * C_g + 200) * (n : ℝ) * (2 : ℝ) ^ (10 * n) := h1
      _ ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (10 * n) := by
            have hstep : (4000 * C_g + 200) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hn_gt (Nat.cast_nonneg n)
            exact mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ (2 : ℝ) ^ (10 * n) * (2 : ℝ) ^ (10 * n) := mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = (N05 n : ℝ) := hpow20.symm
  refine ⟨C_g, hCg1, n₁, hn₁.1, fun n hn => ?_⟩
  set N := N05 n
  set r₀ := ⌈C_g * (2 : ℝ) ^ (10 * n) * L05 n⌉₊
  have hn20 : 20 ≤ n := le_trans hn₁.1 hn
  have hLlo := (L05_bounds (by omega : 10 ≤ n)).1
  have hLpos : 0 < L05 n := L05_pos (by omega)
  have hL200 : (200 : ℝ) ≤ L05 n := by
    have hnR : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
    linarith only [hLlo, hnR]
  have hr0_ge : C_g * (2 : ℝ) ^ (10 * n) * L05 n ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hCg2 : (1 : ℝ) ≤ C_g * (2 : ℝ) ^ (10 * n) :=
    one_le_mul_of_one_le_of_one_le hCg1 (one_le_pow₀ (by norm_num))
  have hr0_pos : 1 ≤ r₀ := by
    have : (1 : ℝ) ≤ (r₀ : ℝ) := le_trans (by nlinarith only [hCg2, hL200]) hr0_ge
    exact_mod_cast this
  have hr0_le_N200 : 200 * (r₀ : ℝ) ≤ (N : ℝ) := by
    have h1 : (r₀ : ℝ) ≤ C_g * (2 : ℝ) ^ (10 * n) * L05 n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := hn₁.2 n hn
    linarith only [h1, h2]
  have h40L : (40 : ℝ) * L05 n ≤ ((200 * r₀ : ℕ) : ℝ) := by
    push_cast; nlinarith only [hCg2, hr0_ge, hLpos]
  refine ⟨h40L, ?_⟩
  -- Prove base-scale bound at `r₀` with constant `(191 / 200) / L05 n`
  have hbase : ∀ u : ℕ, r₀ ≤ u → u ≤ N →
      ((191 / 200 : ℝ) / L05 n) * (r₀ : ℝ) ≤ ((primeSet n ∩ Ioc (u - r₀) u).card : ℝ) := by
    intro u hur huN
    set a : ℝ := ((N + u - r₀ : ℕ) : ℝ)
    set b : ℝ := ((N + u : ℕ) : ℝ)
    have ha_ge_N : (N : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast (by omega : N ≤ N + u - r₀)
    have hb_le_2N : b ≤ 2 * (N : ℝ) := by
      have : b ≤ ((2 * N : ℕ) : ℝ) := by dsimp only [b]; exact_mod_cast (by omega : N + u ≤ 2 * N)
      push_cast at this; exact this
    have hba : b - a = (r₀ : ℝ) := by
      have : N + u - r₀ + r₀ = N + u := by omega
      have hR : ((N + u - r₀ : ℕ) : ℝ) + (r₀ : ℝ) = ((N + u : ℕ) : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have ha_pos : 0 < a := lt_of_lt_of_le (by exact_mod_cast N05_pos n) ha_ge_N
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos (by linarith only [hba, Nat.cast_nonneg (α := ℝ) r₀])
    have ha1 : 1 ≤ a := le_trans (by exact_mod_cast (by omega : 1 ≤ N)) ha_ge_N
    have hab : a ≤ b := by linarith only [hba, Nat.cast_nonneg (α := ℝ) r₀]
    have hr0_small : 200 * (r₀ : ℝ) ≤ a := le_trans hr0_le_N200 ha_ge_N
    have hr0_small_b : 200 * (r₀ : ℝ) ≤ b := le_trans hr0_small hab
    set T : ℝ := 100 * b / (r₀ : ℝ)
    have hr0_posR : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr0_pos
    have hT20 : 20 ≤ T := by
      dsimp only [T]; rw [le_div_iff₀ hr0_posR]; linarith only [hr0_small_b]
    have hTpos : 0 < T := by linarith only [hT20]
    have h1T : 1 / T = (r₀ : ℝ) / (100 * b) := by dsimp only [T]; field_simp [hr0_posR.ne', hb_pos.ne']
    have h2T : 2 / T = 2 * (1 / T) := by ring
    have hlog_a_ge : 200 ≤ Real.log a := le_trans hL200 (by unfold L05; exact Real.log_le_log (by exact_mod_cast N05_pos n) ha_ge_N)
    have hα_ge : 2 / T ≤ Real.log a + 1 / T := by
      have h1 : 1 / T ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hT20
      linarith only [h2T, h1, hlog_a_ge]
    have hlog_ba_lo : (r₀ : ℝ) / b ≤ Real.log b - Real.log a := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      rw [Real.log_div ha_pos.ne' hb_pos.ne'] at h1
      have h2 : a / b - 1 = -((r₀ : ℝ) / b) := by field_simp [hb_pos.ne']; linarith only [hba]
      rw [h2] at h1; linarith only [h1]
    have hlog_ba_hi : Real.log b - Real.log a ≤ (r₀ : ℝ) / a := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
      have h2 : b / a - 1 = (r₀ : ℝ) / a := by field_simp [ha_pos.ne']; linarith only [hba]
      rw [h2] at h1; exact h1
    have hαβ : Real.log a + 1 / T ≤ Real.log b - 1 / T := by
      have h1 : 2 / T ≤ (r₀ : ℝ) / b := by
        rw [h2T, h1T]
        have heq : 2 * ((r₀ : ℝ) / (100 * b)) = (1 / 50) * ((r₀ : ℝ) / b) := by ring
        rw [heq]; linarith only [div_nonneg hr0_posR.le hb_pos.le]
      linarith only [h2T, h1, hlog_ba_lo]
    obtain ⟨hW, hWsum⟩ := hWbd T hT20
    have hexp := integrated_explicit_lower Z hRH hTpos hW ha1 hab hα_ge hαβ
    -- Lower bound main term `2 * (√b * exp(-1/T) - √a) ≥ 0.98 * r₀ / √b`
    have hmain : (98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b ≤
        2 * (Real.sqrt b * Real.exp (-1 / T) - Real.sqrt a) := by
      have hsq_diff : (r₀ : ℝ) / Real.sqrt b ≤ 2 * (Real.sqrt b - Real.sqrt a) := by
        have hid : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = (r₀ : ℝ) := by
          nlinarith only [Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le, hba]
        have hsum_le : Real.sqrt b + Real.sqrt a ≤ 2 * Real.sqrt b := by
          linarith only [Real.sqrt_le_sqrt hab]
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hb_pos)]
        have hdiff_nn : 0 ≤ Real.sqrt b - Real.sqrt a := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
        have hmul := mul_le_mul_of_nonneg_left hsum_le hdiff_nn
        linarith only [hid, hmul]
      have hexp_ge : 1 - 1 / T ≤ Real.exp (-1 / T) := by
        have h1 := Real.add_one_le_exp (-1 / T)
        have h2 : -1 / T + 1 = 1 - 1 / T := by ring
        linarith only [h1, h2]
      have hterm : 2 * Real.sqrt b * (1 / T) = (2 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b := by
        rw [h1T]
        have hsb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb_pos.le
        have hsb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        field_simp [hsb_ne, hb_pos.ne']; linarith only [hsb]
      have hmul_b : Real.sqrt b * (1 - 1 / T) ≤ Real.sqrt b * Real.exp (-1 / T) :=
        mul_le_mul_of_nonneg_left hexp_ge (Real.sqrt_nonneg b)
      have h98 : (98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b =
          (r₀ : ℝ) / Real.sqrt b - (2 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b := by ring
      linarith only [hsq_diff, hterm, hmul_b, h98]
    -- Upper bound trivial term `≤ 1`
    have htriv : 2 * ((Real.log b - Real.log a) / (Real.log a + 1 / T)) ≤ 1 := by
      have h1 : Real.log b - Real.log a ≤ 1 := by
        refine hlog_ba_hi.trans ?_
        rw [div_le_one ha_pos]; linarith only [hr0_small, hr0_posR]
      have h2 : (2 : ℝ) ≤ Real.log a + 1 / T := by linarith only [hlog_a_ge, show 0 < 1 / T by positivity]
      rw [mul_div_assoc', div_le_one (by linarith only [h2])]; linarith only [h1, h2]
    -- Upper bound spectral integral `≤ 600 * C_W * L05 n`
    have hspec : |∫ u in (Real.log a + 1 / T)..(Real.log b - 1 / T), spectrum Z T u| ≤
        600 * C_W * L05 n := by
      have hlen : (Real.log b - 1 / T) - (Real.log a + 1 / T) ≤ (r₀ : ℝ) / a := by
        linarith only [hlog_ba_hi, show 0 < 1 / T by positivity]
      have hlenT : ((Real.log b - 1 / T) - (Real.log a + 1 / T)) * T ≤ 200 := by
        have hb2a : b ≤ 2 * a := by linarith only [hba, hr0_small, hr0_posR]
        have hprod : ((r₀ : ℝ) / a) * T = 100 * (b / a) := by
          dsimp only [T]; field_simp [ha_pos.ne', hr0_posR.ne']
        have h1 : ((Real.log b - 1 / T) - (Real.log a + 1 / T)) * T ≤ ((r₀ : ℝ) / a) * T :=
          mul_le_mul_of_nonneg_right hlen hTpos.le
        have h2 : b / a ≤ 2 := (div_le_iff₀ ha_pos).mpr hb2a
        linarith only [hprod, h1, h2]
      have hlogT : Real.log T ≤ 3 * L05 n := by
        have hT_le : T ≤ (N : ℝ) ^ 3 := by
          have hr1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr0_pos
          have hN16 : (16 : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 20 * n) : 2 ^ 4 ≤ N)
          calc
            T = 100 * b / (r₀ : ℝ) := rfl
            _ ≤ 100 * b / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hr1
            _ = 100 * b := div_one _
            _ ≤ 200 * (N : ℝ) := by linarith only [hb_le_2N]
            _ ≤ (N : ℝ) ^ 3 := by
                  have hsq : (200 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN16]
                  have : (200 : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 * (N : ℝ) :=
                    mul_le_mul_of_nonneg_right hsq (by linarith only [hN16])
                  linarith only [this, show (N : ℝ) ^ 2 * (N : ℝ) = (N : ℝ) ^ 3 by ring]
        have h1 := Real.log_le_log hTpos hT_le
        rw [Real.log_pow] at h1; simpa [L05, N] using h1
      calc
        |∫ u in (Real.log a + 1 / T)..(Real.log b - 1 / T), spectrum Z T u|
          ≤ ((Real.log b - 1 / T) - (Real.log a + 1 / T)) * ∑' k, W Z T k :=
              abs_integral_spectrum_le Z hW hαβ
        _ ≤ ((Real.log b - 1 / T) - (Real.log a + 1 / T)) * (C_W * T * Real.log T) :=
              mul_le_mul_of_nonneg_left hWsum (sub_nonneg.mpr hαβ)
        _ = (((Real.log b - 1 / T) - (Real.log a + 1 / T)) * T) * (C_W * Real.log T) := by ring
        _ ≤ 200 * (C_W * (3 * L05 n)) := by
              apply mul_le_mul hlenT (mul_le_mul_of_nonneg_left hlogT hCW_pos.le)
                (mul_nonneg hCW_pos.le (Real.log_nonneg (by linarith only [hT20]))) (by norm_num)
        _ = 600 * C_W * L05 n := by ring
    -- Combine into lower bound on `∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k`
    have hsum_weighted : (98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b - (600 * C_W * L05 n + 1) ≤
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / Real.sqrt k := by
      have hsp := (abs_le.mp hspec).2
      linarith only [hexp, hmain, htriv, hsp]
    have hsum_Λ : Real.sqrt a * ((98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b - (600 * C_W * L05 n + 1)) ≤
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k := by
      have h1 : Real.sqrt a * (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k / Real.sqrt k) ≤ ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k := by
        rw [mul_sum]
        refine sum_le_sum fun k hk => ?_
        have hk_gt : a < (k : ℝ) := (Nat.floor_lt ha_pos.le).mp (mem_Ioc.mp hk).1
        have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (lt_trans ha_pos hk_gt)
        rw [mul_div_assoc', div_le_iff₀ hsk_pos]
        exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk_gt.le) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_comm _ _)
      exact (mul_le_mul_of_nonneg_left hsum_weighted (Real.sqrt_nonneg a)).trans h1
    -- Bound `√a / √b ≥ 99 / 100`
    have hratio_ab : (99 / 100 : ℝ) ≤ Real.sqrt a / Real.sqrt b := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hb_pos)]
      have hsq : ((99 / 100 : ℝ) * Real.sqrt b) ^ 2 ≤ (Real.sqrt a) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
        linarith only [hba, hr0_small, hr0_posR]
      nlinarith only [hsq, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hmain_Λ : (97 / 100 : ℝ) * (r₀ : ℝ) - Real.sqrt b * (600 * C_W * L05 n + 1) ≤
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Λ k := by
      have h1 : (97 / 100 : ℝ) * (r₀ : ℝ) ≤ Real.sqrt a * ((98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b) := by
        have heq : Real.sqrt a * ((98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b) =
            (Real.sqrt a / Real.sqrt b) * ((98 / 100 : ℝ) * (r₀ : ℝ)) := by ring
        rw [heq]
        have hstep : (99 / 100 : ℝ) * ((98 / 100 : ℝ) * (r₀ : ℝ)) ≤
            (Real.sqrt a / Real.sqrt b) * ((98 / 100 : ℝ) * (r₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hratio_ab (by positivity)
        linarith only [hstep, hr0_posR]
      have h2 : Real.sqrt a * (600 * C_W * L05 n + 1) ≤ Real.sqrt b * (600 * C_W * L05 n + 1) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hab) (by positivity)
      have hdist : Real.sqrt a * ((98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b - (600 * C_W * L05 n + 1)) =
          Real.sqrt a * ((98 / 100 : ℝ) * (r₀ : ℝ) / Real.sqrt b) - Real.sqrt a * (600 * C_W * L05 n + 1) := by ring
      linarith only [hsum_Λ, h1, h2, hdist]
    -- Subtract prime powers (`≤ 18 * √(2*N)`) and convert to prime count
    have hpp : (∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime), Λ k) ≤ 18 * Real.sqrt ((2 * N : ℕ) : ℝ) := by
      have hsub : (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => ¬ k.Prime) ⊆ (Icc 1 (2 * N)).filter (fun k => ¬ k.Prime) := by
        intro k hk; simp only [mem_filter, mem_Ioc, mem_Icc] at hk ⊢
        have hfl_b : ⌊b⌋₊ = N + u := Nat.floor_natCast (N + u)
        exact ⟨⟨by omega, by omega⟩, hk.2⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans
        (sum_nonprime_vonMangoldt_le (2 * N))
    have hprime_Λ : (∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Λ k) ≤
        Real.log (2 * (N : ℝ)) * ((primeSet n ∩ Ioc (u - r₀) u).card : ℝ) := by
      have hfl_a : ⌊a⌋₊ = N + u - r₀ := Nat.floor_natCast (N + u - r₀)
      have hfl_b : ⌊b⌋₊ = N + u := Nat.floor_natCast (N + u)
      have hbij : (∑ k ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Λ k) =
          ∑ i ∈ primeSet n ∩ Ioc (u - r₀) u, Real.log ((N + i : ℕ) : ℝ) := by
        symm; refine sum_bij (fun i _ => N + i) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [mem_inter, primeSet, mem_filter, mem_Icc, mem_Ioc, hfl_a, hfl_b] at hi ⊢
          exact ⟨⟨by omega, by omega⟩, hi.1.2⟩
        · intro _ _ _ _ heq; omega
        · intro k hk
          simp only [mem_filter, mem_Ioc, hfl_a, hfl_b] at hk
          refine ⟨k - N, ?_, by omega⟩
          simp only [mem_inter, primeSet, mem_filter, mem_Icc, mem_Ioc]
          refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega, by omega⟩
          rw [Nat.add_sub_cancel' (by omega)]; exact hk.2
        · intro i hi
          have hp : (N + i).Prime := (mem_filter.mp (mem_inter.mp hi).1).2
          exact (ArithmeticFunction.vonMangoldt_apply_prime hp).symm
      rw [hbij]
      calc
        _ ≤ ∑ _i ∈ primeSet n ∩ Ioc (u - r₀) u, Real.log (2 * (N : ℝ)) := by
            refine sum_le_sum fun i hi => ?_
            have hi' := mem_Icc.mp (primeSet_sub n (mem_inter.mp hi).1)
            apply Real.log_le_log (by exact_mod_cast (by omega : 0 < N + i))
            exact_mod_cast (by omega : N + i ≤ 2 * N)
        _ = Real.log (2 * (N : ℝ)) * ((primeSet n ∩ Ioc (u - r₀) u).card : ℝ) := by
            rw [sum_const, nsmul_eq_mul]; ring
    have hsplit_Λ := sum_filter_add_sum_filter_not (Ioc ⌊a⌋₊ ⌊b⌋₊) Nat.Prime (fun k => Λ k)
    have hsqrt_2N : Real.sqrt ((2 * N : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) := by
      have hsq : (Real.sqrt ((2 * N : ℕ) : ℝ)) ^ 2 ≤ ((3 / 2 : ℝ) * (2 : ℝ) ^ (10 * n)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← pow_mul]
        have h2N : ((2 * N : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (20 * n) := by unfold N N05; push_cast; rfl
        have h20 : (2 : ℝ) ^ (10 * n * 2) = (2 : ℝ) ^ (20 * n) := by congr 1; omega
        rw [h2N, h20]
        linarith only [show (0 : ℝ) < (2 : ℝ) ^ (20 * n) by positivity]
      nlinarith only [hsq, Real.sqrt_nonneg ((2 * N : ℕ) : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity]
    have hsqrt_b : Real.sqrt b ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) :=
      (Real.sqrt_le_sqrt (by dsimp only [b]; exact_mod_cast (by omega : N + u ≤ 2 * N) : b ≤ ((2 * N : ℕ) : ℝ))).trans hsqrt_2N
    have herr_le : Real.sqrt b * (600 * C_W * L05 n + 1) + 18 * Real.sqrt ((2 * N : ℕ) : ℝ) ≤
        (1 / 200 : ℝ) * (r₀ : ℝ) := by
      have h1 : Real.sqrt b * (600 * C_W * L05 n + 1) ≤
          (3 / 2 : ℝ) * (2 : ℝ) ^ (10 * n) * (600 * C_W * L05 n + 1) :=
        mul_le_mul_of_nonneg_right hsqrt_b (by positivity)
      have h2 : 18 * Real.sqrt ((2 * N : ℕ) : ℝ) ≤ 27 * (2 : ℝ) ^ (10 * n) := by linarith only [hsqrt_2N]
      have h3 : (3 / 2 : ℝ) * (600 * C_W * L05 n + 1) + 27 ≤ C_2 * L05 n := by
        dsimp only [C_2]; nlinarith only [hL200, hCW_pos]
      have h4 : Real.sqrt b * (600 * C_W * L05 n + 1) + 18 * Real.sqrt ((2 * N : ℕ) : ℝ) ≤
          C_2 * (2 : ℝ) ^ (10 * n) * L05 n := by
        have hm := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * n) by positivity)
        linarith only [h1, h2, hm]
      have hCg_ge : 200 * C_2 ≤ C_g := le_max_right _ _
      have h5 : 200 * (C_2 * (2 : ℝ) ^ (10 * n) * L05 n) ≤ C_g * (2 : ℝ) ^ (10 * n) * L05 n := by
        have hm := mul_le_mul_of_nonneg_right hCg_ge (by positivity : 0 ≤ (2 : ℝ) ^ (10 * n) * L05 n)
        linarith only [hm]
      linarith only [h4, h5, hr0_ge]
    have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ (1005 / 1000 : ℝ) * L05 n := by
      have hmul : Real.log (2 * (N : ℝ)) = Real.log 2 + L05 n := by
        rw [Real.log_mul (by norm_num) (by exact_mod_cast (N05_pos n).ne')]; rfl
      have hlog2 := Real.log_two_lt_d9
      linarith only [hmul, hlog2, hL200]
    have hmain_cnt : (965 / 1000 : ℝ) * (r₀ : ℝ) ≤
        (1005 / 1000 : ℝ) * L05 n * ((primeSet n ∩ Ioc (u - r₀) u).card : ℝ) := by
      have h1 : (965 / 1000 : ℝ) * (r₀ : ℝ) ≤ Real.log (2 * (N : ℝ)) * ((primeSet n ∩ Ioc (u - r₀) u).card : ℝ) := by
        linarith only [hmain_Λ, hsplit_Λ, hpp, hprime_Λ, herr_le]
      have h2 := mul_le_mul_of_nonneg_right hlog2N_le (Nat.cast_nonneg (α := ℝ) (primeSet n ∩ Ioc (u - r₀) u).card)
      linarith only [h1, h2]
    have hdiv : ((191 / 200 : ℝ) / L05 n) * (r₀ : ℝ) * ((1005 / 1000 : ℝ) * L05 n) ≤ (965 / 1000 : ℝ) * (r₀ : ℝ) := by
      have heq : ((191 / 200 : ℝ) / L05 n) * (r₀ : ℝ) * ((1005 / 1000 : ℝ) * L05 n) =
          (191 * 1005 / 200000 : ℝ) * (r₀ : ℝ) := by field_simp [hLpos.ne']; ring
      rw [heq]; linarith only [hr0_posR]
    have hpos_fac : 0 < (1005 / 1000 : ℝ) * L05 n := by positivity
    nlinarith only [hmain_cnt, hdiv, hpos_fac]
  intro u r hr hru huN
  have hg := gap_from_base_scale (k₀ := 200) hr0_pos (by decide) (by positivity) hbase u r hr hru huN
  refine le_trans ?_ hg
  have hconst : (19 / 20 : ℝ) ≤ ((200 : ℝ) / ((200 : ℝ) + 1)) * (191 / 200 : ℝ) := by norm_num
  have h1 := mul_le_mul_of_nonneg_right hconst (div_nonneg (Nat.cast_nonneg r) hLpos.le)
  have heq1 : (19 / 20 : ℝ) / L05 n * (r : ℝ) = (19 / 20 : ℝ) * ((r : ℝ) / L05 n) := by ring
  have heq2 : ((200 : ℝ) / ((200 : ℝ) + 1)) * ((191 / 200 : ℝ) / L05 n) * (r : ℝ) =
      (((200 : ℝ) / ((200 : ℝ) + 1)) * (191 / 200 : ℝ)) * ((r : ℝ) / L05 n) := by ring
  linarith

/-! ### 5. Flattened Disjoint Even/Odd Prime Supplies -/

/-- Main prime realization theorem: produces disjoint subsets `P_even, P_odd ⊆ primeSet n`
with EXACT constant density `μ_P = (19 / 40) / L05 n ≥ (9 / 20) / L05 n`, gap bound `(2/5)/L`
at `r_max ≤ C_r * 2^(10*n) * L05 n`, and `errSq ≤ C_P * m * N05 n` for ALL `1 ≤ m ≤ N05 n`. -/
theorem prime_even_odd_realize (hRH : RiemannHypothesis) :
    ∃ C_P C_r : ℝ, 1 ≤ C_P ∧ 1 ≤ C_r ∧ ∃ n₀ : ℕ, 20 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n →
      ∃ r_max : ℕ, ∃ P_even P_odd : Finset ℕ,
        P_even ⊆ primeSet n ∧ P_odd ⊆ primeSet n ∧ Disjoint P_even P_odd ∧
        (40 : ℝ) * L05 n ≤ (r_max : ℝ) ∧
        (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n ∧
        (∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
          (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((P_even ∩ Ioc (u - r) u).card : ℝ)) ∧
        (∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
          (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((P_odd ∩ Ioc (u - r) u).card : ℝ)) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ N05 n →
          errSq (uBool P_even) ((19 / 40 : ℝ) / L05 n) (N05 n) m ≤ C_P * (m : ℝ) * (N05 n : ℝ)) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ N05 n →
          errSq (uBool P_odd) ((19 / 40 : ℝ) / L05 n) (N05 n) m ≤ C_P * (m : ℝ) * (N05 n : ℝ)) := by
  obtain ⟨C_def, C_sur, hCdef_pos, hCsur_pos, hl2_raw⟩ := primeSet_errDef_errSur hRH
  obtain ⟨C_g, hCg1, n₁, hn₁, hgap_raw⟩ := primeSet_gap hRH
  let C_P : ℝ := 4 * 65 ^ 2 + 260 * C_def + 2 * C_sur + 130 * 300 ^ 2 * C_def + 1
  let C_r : ℝ := 8000 * C_g
  refine ⟨C_P, C_r, by dsimp only [C_P]; linarith, by dsimp only [C_r]; linarith, n₁, hn₁, fun n hn => ?_⟩
  have hn20 : 20 ≤ n := le_trans hn₁ hn
  have hLpos : 0 < L05 n := L05_pos (by omega)
  have hL200 : (200 : ℝ) ≤ L05 n := by
    have h1 := (L05_bounds (by omega : 10 ≤ n)).1
    have h2 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
    linarith
  set r_base := 200 * ⌈C_g * (2 : ℝ) ^ (10 * n) * L05 n⌉₊
  obtain ⟨h40L, hgap_base⟩ := hgap_raw n hn
  set d := (19 / 20 : ℝ) / L05 n
  set μ_lo := 1 / Real.log (2 * (N05 n : ℝ))
  set μ_hi := 1 / L05 n
  have hd_pos : 0 < d := by positivity
  have hd_le1 : d ≤ 1 := by
    dsimp only [d]; rw [div_le_one hLpos]; linarith
  have hlog2N_le : Real.log (2 * (N05 n : ℝ)) ≤ (201 / 200 : ℝ) * L05 n := by
    have hmul : Real.log (2 * (N05 n : ℝ)) = Real.log 2 + L05 n := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (N05_pos n).ne')]; rfl
    have hlog2 := Real.log_two_lt_d9
    linarith only [hmul, hlog2, hL200]
  have hlog2N_pos : 0 < Real.log (2 * (N05 n : ℝ)) := by
    apply Real.log_pos
    have hN1 : (1 : ℝ) ≤ (N05 n : ℝ) := by exact_mod_cast N05_pos n
    linarith only [hN1]
  have hμ_gap : (1 / 300 : ℝ) / L05 n ≤ μ_lo - (33 / 32 : ℝ) * d := by
    have h1 : (200 / 201 : ℝ) / L05 n ≤ μ_lo := by
      dsimp only [μ_lo]
      rw [div_le_div_iff₀ hLpos hlog2N_pos]; linarith only [hlog2N_le]
    dsimp only [d]
    have h2 : (200 / 201 : ℝ) / L05 n - (33 / 32 : ℝ) * ((19 / 20 : ℝ) / L05 n) =
        ((200 / 201 - 33 / 32 * (19 / 20)) : ℝ) / L05 n := by ring
    have h3 : (1 / 300 : ℝ) ≤ 200 / 201 - 33 / 32 * (19 / 20) := by norm_num
    have h4 := div_le_div_of_nonneg_right h3 hLpos.le
    linarith only [h1, h2, h4]
  have hμ_lt : (33 / 32 : ℝ) * d < μ_lo := by
    have : 0 < (1 / 300 : ℝ) / L05 n := by positivity
    linarith only [hμ_gap, this]
  have hγ_le : μ_hi / (μ_lo - (33 / 32 : ℝ) * d) ≤ 300 := by
    rw [div_le_iff₀ (sub_pos.mpr hμ_lt)]
    have hmul := mul_le_mul_of_nonneg_left hμ_gap (by norm_num : (0 : ℝ) ≤ 300)
    have h300 : 300 * ((1 / 300 : ℝ) / L05 n) = μ_hi := by dsimp only [μ_hi]; ring
    linarith only [hmul, h300]
  have hdef_all : ∀ m : ℕ, 1 ≤ m → m ≤ r_base →
      errDef (uBool (primeSet n)) μ_lo (N05 n) m ≤ C_def * (m : ℝ) * (N05 n : ℝ) := by
    intro m hm1 _
    by_cases hmN : m ≤ N05 n
    · exact (hl2_raw n (by omega) m hm1 hmN).1
    · unfold errDef; rw [Icc_eq_empty (by omega), sum_empty]; positivity
  have hsur_all : ∀ m : ℕ, 1 ≤ m → m ≤ r_base →
      errSur (uBool (primeSet n)) μ_hi (N05 n) m ≤ C_sur * (m : ℝ) * (N05 n : ℝ) := by
    intro m hm1 _
    by_cases hmN : m ≤ N05 n
    · exact (hl2_raw n (by omega) m hm1 hmN).2
    · unfold errSur; rw [Icc_eq_empty (by omega), sum_empty]; positivity
  have hflat := flatten_band_l2 (N := N05 n) (r_max := r_base) (d := d) (μ_lo := μ_lo) (μ_hi := μ_hi)
    (C_def := C_def) (C_sur := C_sur) (U := primeSet n) hd_pos hμ_lt hCdef_pos.le hCsur_pos.le
    hgap_base hdef_all hsur_all
  dsimp only at hflat
  set P_flat := (Icc 1 (N05 n)).filter (fun i => qPick (uBool (primeSet n)) d i = true)
  obtain ⟨hflat_sub, hflat_gap, hflat_l2⟩ := hflat
  set P_even := evenSub P_flat
  set P_odd := oddSub P_flat
  set r_max := 20 * r_base
  have hrm_lo : (40 : ℝ) * L05 n ≤ (r_max : ℝ) := by
    dsimp only [r_max]; push_cast; linarith
  have hrm_hi : (r_max : ℝ) ≤ C_r * (2 : ℝ) ^ (10 * n) * L05 n := by
    have hceil : (⌈C_g * (2 : ℝ) ^ (10 * n) * L05 n⌉₊ : ℝ) ≤ 2 * (C_g * (2 : ℝ) ^ (10 * n) * L05 n) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C_g * (2 : ℝ) ^ (10 * n) * L05 n)).le
      have h2 : (1 : ℝ) ≤ C_g * (2 : ℝ) ^ (10 * n) :=
        one_le_mul_of_one_le_of_one_le hCg1 (one_le_pow₀ (by norm_num))
      nlinarith only [h1, h2, hL200]
    dsimp only [r_max, r_base, C_r]; push_cast; linarith
  have hgap_half : ∀ V : Finset ℕ,
      (∀ u r : ℕ, ((P_flat ∩ Ioc (u - r) u).card : ℝ) ≤ 2 * ((V ∩ Ioc (u - r) u).card : ℝ) + 1) →
      ∀ u r : ℕ, r_max ≤ r → r ≤ u → u ≤ N05 n →
        (2 / 5 : ℝ) / L05 n * (r : ℝ) ≤ ((V ∩ Ioc (u - r) u).card : ℝ) := by
    intro V hV u r hr hru huN
    have h1 := hflat_gap u r hru huN
    have h2 := hV u r
    have hrb_le : (r_base : ℝ) ≤ (r : ℝ) / 20 := by
      have : (20 * r_base : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hrb_d : (r_base : ℝ) * d ≤ (19 / 400 : ℝ) * ((r : ℝ) / L05 n) := by
      have hmul := mul_le_mul_of_nonneg_right hrb_le hd_pos.le
      refine hmul.trans_eq ?_
      dsimp only [d]; ring
    have hr_div_L : (800 : ℝ) ≤ (r : ℝ) / L05 n := by
      rw [le_div_iff₀ hLpos]
      have : (20 * (40 : ℝ) * L05 n) ≤ (r : ℝ) := by
        have hrmR : (20 * (r_base : ℝ)) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      linarith
    have hd_r : d * (r : ℝ) = (19 / 20 : ℝ) * ((r : ℝ) / L05 n) := by dsimp only [d]; ring
    have h2_le : (2 : ℝ) ≤ (1 / 400 : ℝ) * ((r : ℝ) / L05 n) := by linarith
    have hstep : (4 / 5 : ℝ) * ((r : ℝ) / L05 n) ≤ 2 * ((V ∩ Ioc (u - r) u).card : ℝ) := by linarith
    have hrew : (2 / 5 : ℝ) / L05 n * (r : ℝ) = (2 / 5 : ℝ) * ((r : ℝ) / L05 n) := by ring
    linarith
  have hflat_l2' : ∀ m : ℕ, 1 ≤ m → m ≤ N05 n →
      errSq (uBool P_flat) d (N05 n) m ≤ (C_P - 1) * (m : ℝ) * (N05 n : ℝ) := by
    intro m hm1 hmN
    refine (hflat_l2 m hm1 hmN).trans ?_
    have h1 : (1 + 64 * d) ^ 2 ≤ 65 ^ 2 := by
      have : 1 + 64 * d ≤ 65 := by linarith
      exact pow_le_pow_left₀ (by positivity) this 2
    have h2 : (μ_hi / (μ_lo - (33 / 32 : ℝ) * d)) ^ 2 ≤ 300 ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by positivity) (sub_pos.mpr hμ_lt).le) hγ_le 2
    have hcoef : 4 * (1 + 64 * d) ^ 2 + 260 * C_def + 2 * C_sur +
        130 * (μ_hi / (μ_lo - (33 / 32 : ℝ) * d)) ^ 2 * C_def ≤ C_P - 1 := by
      dsimp only [C_P]; nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m)) (Nat.cast_nonneg _)
  have hd_half : d / 2 = (19 / 40 : ℝ) / L05 n := by dsimp only [d]; ring
  refine ⟨r_max, P_even, P_odd,
    (evenSub_subset P_flat).trans hflat_sub,
    (oddSub_subset P_flat).trans hflat_sub,
    evenSub_disjoint_oddSub P_flat,
    hrm_lo, hrm_hi, ?_, ?_, ?_, ?_⟩
  · exact hgap_half P_even fun u r => by exact_mod_cast (evenOdd_interval_card P_flat (u - r) u).1.2
  · exact hgap_half P_odd fun u r => by exact_mod_cast (evenOdd_interval_card P_flat (u - r) u).2.2
  · intro m hm1 hmN
    have h := (evenOdd_errSq hm1 (hflat_l2' m hm1 hmN)).1
    rw [hd_half] at h
    exact h.trans_eq (by ring)
  · intro m hm1 hmN
    have h := (evenOdd_errSq hm1 (hflat_l2' m hm1 hmN)).2
    rw [hd_half] at h
    exact h.trans_eq (by ring)

end X05Prime
