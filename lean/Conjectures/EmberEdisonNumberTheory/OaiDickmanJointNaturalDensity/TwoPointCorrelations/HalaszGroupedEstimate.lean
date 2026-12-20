import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.HalaszNumericalErrors
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.HalaszInnerApproximation
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquare
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Erdos970 (VerticalIntegral VerticalIntegral')

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszWindowPerron.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Erdos970 Finset

lemma halasz_LSeries_line_continuous (a : ℕ → ℂ) (ha : LSeriesSummable a 1) :
    Continuous (fun t : ℝ => LSeries a (1 + (t : ℂ) * I)) := by
  change Continuous (fun t : ℝ => ∑' n, LSeries.term a (1 + (t : ℂ) * I) n)
  refine continuous_tsum (u := fun n => ‖LSeries.term a 1 n‖) ?_ ha.norm ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      simp only [LSeries.term_zero]
      exact continuous_const
    · simp_rw [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) by
          fun_prop).const_cpow (Or.inl (by exact_mod_cast hn))
      · intro t
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn))
  · intro n t
    simp [LSeries.norm_term_eq]

lemma halasz_LSeries_line_bound (a : ℕ → ℂ) (ha : LSeriesSummable a 1) (t : ℝ) :
    ‖LSeries a (1 + (t : ℂ) * I)‖ ≤ ∑' n, ‖LSeries.term a 1 n‖ := by
  apply tsum_of_norm_bounded ha.norm.hasSum
  intro n
  simp [LSeries.norm_term_eq]

lemma halasz_LSeries_perron_integrable (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * I) *
      modFivePerronKernel x (1 + (t : ℂ) * I)) := by
  have hk := modFivePerronKernel_integrable hx (by norm_num : (1 / 2 : ℝ) ≤ 1)
  simp only [Complex.ofReal_one] at hk
  apply (hk.norm.const_mul (∑' n, ‖LSeries.term a 1 n‖)).mono'
    ((halasz_LSeries_line_continuous a ha).aestronglyMeasurable.mul hk.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.mul_apply]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (halasz_LSeries_line_bound a ha t) (norm_nonneg _)

lemma halasz_LSeries_window_integrable (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Integrable (fun t : ℝ => LSeries a (1 + (t : ℂ) * I) *
      halaszPerronWindowKernel x δ (1 + (t : ℂ) * I)) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hi := (((halasz_LSeries_perron_integrable a ha hy).const_mul
    ((1 + δ : ℝ) : ℂ)).sub (halasz_LSeries_perron_integrable a ha hx)).div_const (δ : ℂ)
  apply hi.congr
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.sub_apply]
  unfold halaszPerronWindowKernel
  ring

theorem halasz_window_perron (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hynat : ∀ n : ℕ, (1 + δ) * x ≠ (n : ℝ)) :
    VerticalIntegral' (fun s => LSeries a s * halaszPerronWindowKernel x δ s) 1 =
      (((1 + δ : ℝ) : ℂ) * halaszTriangularSum a ((1 + δ) * x) -
        halaszTriangularSum a x) / (δ : ℂ) := by
  have hy : 0 < (1 + δ) * x := mul_pos (by linarith) hx
  have hxI := halasz_LSeries_perron_integrable a ha hx
  have hyI := halasz_LSeries_perron_integrable a ha hy
  have hxP := modFivePerron_finite_sum a hx (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hxnat
  have hyP := modFivePerron_finite_sum a hy (by norm_num : (1 / 2 : ℝ) ≤ 1) ha hynat
  change _ = (((1 + δ : ℝ) : ℂ) * _ - _) / (δ : ℂ)
  rw [halaszTriangularSum, halaszTriangularSum, ← hxP, ← hyP]
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, Complex.ofReal_one]
  have he (t : ℝ) : LSeries a (1 + (t : ℂ) * I) *
      halaszPerronWindowKernel x δ (1 + (t : ℂ) * I) =
      (((1 + δ : ℝ) : ℂ) * (LSeries a (1 + (t : ℂ) * I) *
        modFivePerronKernel ((1 + δ) * x) (1 + (t : ℂ) * I)) -
        LSeries a (1 + (t : ℂ) * I) * modFivePerronKernel x (1 + (t : ℂ) * I)) /
          (δ : ℂ) := by unfold halaszPerronWindowKernel; ring
  simp_rw [he]
  rw [integral_div, integral_sub (hyI.const_mul _) hxI, integral_const_mul]
  ring

theorem halasz_window_unsmoothing (a : ℕ → ℂ) (ha : LSeriesSummable a 1)
    {x B : ℝ} (hx : 0 < x) (m : ℕ) (hm : 0 < m)
    (hxnat : ∀ n : ℕ, x ≠ (n : ℝ))
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖VerticalIntegral' (fun s => LSeries a s * halaszPerronWindowKernel x (m / x) s) 1 -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n‖ ≤ B * m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he : (1 + (m : ℝ) / x) * x = x + m := by field_simp
  have hynat (n : ℕ) : (1 + (m : ℝ) / x) * x ≠ (n : ℝ) := by
    rw [he]
    intro h
    by_cases hmn : m ≤ n
    · apply hxnat (n - m)
      rw [Nat.cast_sub hmn]
      linarith
    · have hnm : (n : ℝ) < m := by exact_mod_cast (Nat.lt_of_not_ge hmn)
      linarith
  rw [halasz_window_perron a ha hx (div_pos hmR hx) hxnat hynat, he]
  have hscale : (((1 + (m : ℝ) / x : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
      halaszTriangularSum a x) / ((m : ℝ) / x : ℝ) =
      (((x + m : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
        (x : ℂ) * halaszTriangularSum a x) / (m : ℂ) := by
    push_cast
    field_simp [hx.ne', Nat.ne_of_gt hm]
  rw [hscale]
  exact halasz_unsmoothing_error a hx m hm hB

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszWindowTail.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open MeasureTheory

lemma halasz_cauchy_tail_right {T : ℝ} (hT : 0 < T) :
    (∫ t in Set.Ioi T, (1 + t ^ 2)⁻¹) ≤ T⁻¹ := by
  rw [integral_Ioi_inv_one_add_sq, ← Real.arctan_inv_of_pos hT]
  exact Real.arctan_le_self (by positivity)

lemma halasz_cauchy_tail_left {T : ℝ} (hT : 0 < T) :
    (∫ t in Set.Iic (-T), (1 + t ^ 2)⁻¹) ≤ T⁻¹ := by
  rw [integral_Iic_inv_one_add_sq, Real.arctan_neg]
  have h := halasz_cauchy_tail_right hT
  rw [integral_Ioi_inv_one_add_sq] at h
  linarith

theorem halasz_integral_truncate (f : ℝ → ℂ) (hf : Integrable f)
    {T D : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    (hbound : ∀ t, ‖f t‖ ≤ D * (1 + t ^ 2)⁻¹) :
    ‖∫ t : ℝ, f t‖ ≤ ‖∫ t in -T..T, f t‖ + 2 * D / T := by
  have hmajor := integrable_inv_one_add_sq.const_mul D
  have hleft : ‖∫ t in Set.Iic (-T), f t‖ ≤ D / T := by
    calc
      _ ≤ ∫ t in Set.Iic (-T), D * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hmajor.restrict (Filter.Eventually.of_forall hbound)
      _ = D * ∫ t in Set.Iic (-T), (1 + t ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ D * T⁻¹ := mul_le_mul_of_nonneg_left (halasz_cauchy_tail_left hT) hD
      _ = _ := by rw [div_eq_mul_inv]
  have hright : ‖∫ t in Set.Ioi T, f t‖ ≤ D / T := by
    calc
      _ ≤ ∫ t in Set.Ioi T, D * (1 + t ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le hmajor.restrict (Filter.Eventually.of_forall hbound)
      _ = D * ∫ t in Set.Ioi T, (1 + t ^ 2)⁻¹ := integral_const_mul _ _
      _ ≤ D * T⁻¹ := mul_le_mul_of_nonneg_left (halasz_cauchy_tail_right hT) hD
      _ = _ := by rw [div_eq_mul_inv]
  have hsplit : (∫ t : ℝ, f t) = (∫ t in Set.Iic (-T), f t) +
      (∫ t in -T..T, f t) + ∫ t in Set.Ioi T, f t := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.restrict hf.restrict,
      (add_sub_cancel), intervalIntegral.integral_Iic_add_Ioi hf.restrict hf.restrict]
  rw [hsplit]
  have hn := (norm_add_le ((∫ t in Set.Iic (-T), f t) + ∫ t in -T..T, f t)
    (∫ t in Set.Ioi T, f t)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
  rw [mul_div_assoc]
  linarith

theorem halasz_window_integral_truncate (P Q F : ℝ → ℂ)
    {x δ T U V W : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 0 < T) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hP : ∀ t, ‖P t‖ ≤ U) (hQ : ∀ t, ‖Q t‖ ≤ V) (hF : ∀ t, ‖F t‖ ≤ W)
    (hint : Integrable (fun t : ℝ => P t * Q t * F t *
      halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I))) :
    ‖∫ t : ℝ, P t * Q t * F t *
      halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      ‖∫ t in -T..T, P t * Q t * F t *
        halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I)‖ +
        40 * x * U * V * W / (δ * T) := by
  refine (halasz_integral_truncate _ hint hT
    (show 0 ≤ U * V * W * (20 * x / δ) by positivity) ?_).trans_eq ?_
  · intro t
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ U * V * W * (20 * x / (δ * (1 + t ^ 2))) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul (hP t) (hQ t) (norm_nonneg _) hU)
            (hF t) (norm_nonneg _) (mul_nonneg hU hV))
          (halasz_perron_window_tail hx hδ hδ1 t) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hU hV) hW)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · congr 1
    ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszTripleEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex MeasureTheory
open scoped Classical

lemma halasz_vertical_integral_norm (G : ℂ → ℂ) :
    ‖VerticalIntegral' G 1‖ ≤ ‖∫ t : ℝ, G (1 + (t : ℂ) * I)‖ := by
  have hnorm : ‖(1 / (2 * Real.pi * I) : ℂ)‖ ≤ 1 := by
    have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simp only [norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_I, mul_one]
    exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr hp
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul, norm_mul, norm_I,
    one_mul, Complex.ofReal_one]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

theorem halasz_prime_triple_estimate : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N : ℕ) (x T A W R : ℝ) (m : ℕ), 0 < x → 0 < m → (m : ℝ) ≤ x →
      (∀ n : ℕ, x ≠ (n : ℝ)) → B ≤ T → 0 ≤ A → 0 ≤ W → 0 ≤ R →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ a b : ℕ → ℂ,
      (∀ p ∈ P, ‖a p‖ ≤ R) → (∀ q ∈ Q, ‖b q‖ ≤ 1) →
      (∀ t ∈ Set.Icc (-T) T, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
    ‖∑ n ∈ Icc 1 ⌊x⌋₊,
      (LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (halaszSmoothFunction f N))) n‖ ≤
      (C * x * A) *
        (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) +
      40 * x * (R * ∑ p ∈ P, Real.log (p : ℝ) / p) *
        (∑ q ∈ Q, Real.log (q : ℝ) / q) * W / ((m / x) * T) +
      R * Real.log (x + m) ^ 2 * m := by
  obtain ⟨C, B, hC, hB, hmid⟩ := halasz_prime_window_middle
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N x T A W R m hx hm hmx hxnat hBT hA hW hR P Q hP hQ a b ha hb hFA hFW
  let c : ℕ → ℂ := LSeries.convolution (halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * b q)) (halaszSmoothFunction f N))
  let D := halaszPrimePolynomial P a
  let E := halaszPrimePolynomial Q b
  let F := fun t : ℝ => LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hsum (t : ℝ) : LSeriesSummable c (1 + (t : ℂ) * I) :=
    (halasz_finite_LSeries_summable P _ _).convolution
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t))
  have hc : LSeriesSummable c 1 := by simpa using hsum 0
  have hline (t : ℝ) : LSeries c (1 + (t : ℂ) * I) = D t * E t * F t := by
    dsimp only [c]
    rw [LSeries_convolution' (halasz_finite_LSeries_summable P _ _)
      ((halasz_finite_LSeries_summable Q _ _).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t)),
      LSeries_convolution' (halasz_finite_LSeries_summable Q _ _)
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t),
      halasz_finite_LSeries, halasz_finite_LSeries,
      halasz_prime_polynomial_series P a hPl t, halasz_prime_polynomial_series Q b hQ t]
    dsimp [D, E, F]
    ring
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < (m : ℝ) / x := div_pos hmR hx
  have hδ1 : (m : ℝ) / x ≤ 1 := (div_le_one hx).mpr hmx
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hpMass : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hqMass : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQ q hq).one_le)) (Nat.cast_nonneg _))
  have hint : Integrable (fun t : ℝ => D t * E t * F t *
      halaszPerronWindowKernel x (m / x) (1 + (t : ℂ) * I)) := by
    simpa only [hline] using halasz_LSeries_window_integrable c hc hx hδ
  have htail := halasz_window_integral_truncate D E F hx hδ hδ1 hT
    (mul_nonneg hR hpMass) hqMass hW
    (halasz_prime_polynomial_bounded P a hPl ha)
    (fun t => by simpa only [one_mul] using halasz_prime_polynomial_bounded Q b hQ hb t)
    hFW hint
  have hmiddle := hmid x (m / x) T A hx hδ hδ1 hBT hA P Q hP hQ a b F hFA
  have hcoeff (n : ℕ) : ‖c n‖ ≤ R * Real.log (n : ℝ) ^ 2 :=
    halasz_triple_coefficient_bound _ _ _ hR
      (halasz_finite_prime_mangoldt_bound P a hPl hR ha)
      (fun n : ℕ => by simpa only [one_mul] using
        halasz_finite_prime_mangoldt_bound Q b hQ (R := 1) (by norm_num) hb n)
      (halasz_smooth_oneBounded f hbound N) n
  have hboundary (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖c n‖ ≤ R * Real.log (x + m) ^ 2 := by
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnle : (n : ℝ) ≤ x + m := by
      have hh : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast (mem_Icc.mp hn).2
      linarith [Nat.floor_le hx.le]
    exact (hcoeff n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg hn1)
        (Real.log_le_log (by positivity) hnle) 2) hR)
  have hunsmooth := halasz_window_unsmoothing c hc hx m hm hxnat hboundary
  have hnorm := halasz_vertical_integral_norm
    (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s)
  simp_rw [hline] at hnorm
  have hcompare := norm_add_le
    (VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
    ((∑ n ∈ Icc 1 ⌊x⌋₊, c n) -
      VerticalIntegral' (fun s => LSeries c s * halaszPerronWindowKernel x (m / x) s) 1)
  rw [add_sub_cancel, norm_sub_rev] at hcompare
  change ‖∑ n ∈ Icc 1 ⌊x⌋₊, c n‖ ≤ _
  dsimp only [D, E, halaszPrimePolynomial] at htail hnorm
  linarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveUnsmoothing.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex Finset ArithmeticFunction
open scoped BigOperators

lemma modFive_smoothed_scale (χ : DirichletCharacter ℂ 5) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * modFiveSmoothedPsi χ x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [modFiveSmoothedPsi, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp

lemma modFive_smoothed_difference (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m) -
      (x : ℂ) * modFiveSmoothedPsi χ x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
          modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [modFive_smoothed_scale χ (by positivity), modFive_smoothed_scale χ hx.ne',
    Nat.floor_add_natCast hx.le]
  have hsplit (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 (⌊x⌋₊ + m), f n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) + (∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), f n) := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive f (by omega : 1 ≤ ⌊x⌋₊ + 1)
        (by omega : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ + m) + 1)).symm
  rw [hsplit]
  have hmain :
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊,
        modFiveMangoldtTwist χ n * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  linear_combination hmain

lemma modFive_mangoldt_norm_le_log (χ : DirichletCharacter ℂ 5) (n : ℕ) : ‖modFiveMangoldtTwist χ n‖ ≤ Real.log (n : ℝ) := by
  unfold modFiveMangoldtTwist
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) vonMangoldt_nonneg).trans
    (by simpa using (vonMangoldt_le_log (n := n)))

lemma modFive_smoothed_remainder (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) (m : ℕ) :
    ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
      modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        (m : ℝ) ^ 2 * Real.log (x + m) := by
  have hy : 0 < x + (m : ℝ) := by positivity
  have hpoint (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
        Real.log (x + m) * m := by
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnlo)
    have hny : (n : ℝ) ≤ x + m := by
      have hb := Nat.floor_le hx.le
      have hc : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast hnhi
      linarith
    have hwt : 0 ≤ x + m - (n : ℝ) := by linarith
    have hwtm : x + m - (n : ℝ) ≤ (m : ℝ) := by linarith
    have hlog : ‖modFiveMangoldtTwist χ n‖ ≤ Real.log (x + m) :=
      (modFive_mangoldt_norm_le_log χ n).trans
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hny)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt]
    exact mul_le_mul hlog hwtm hwt (le_trans (norm_nonneg _) hlog)
  have hc : #(Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) = m := by
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        ‖modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), Real.log (x + m) * m :=
      sum_le_sum hpoint
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; ring

lemma modFive_twistedPsi_sum (χ : DirichletCharacter ℂ 5) (x : ℝ) :
    modFiveTwistedPsi χ x = ∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n := by
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) =
      ∑ n ∈ Icc 0 ⌊x⌋₊, modFiveMangoldtTwist χ n := by
    apply sum_subset
    · intro n hn
      obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨by omega, hnN⟩
    · intro n hn hnot
      have hn0 : n = 0 := by
        have := mem_Icc.mp hn
        have hn1 : ¬1 ≤ n := by
          intro hn1
          exact hnot (mem_Icc.mpr ⟨hn1, this.2⟩)
        omega
      subst n
      simp [modFiveMangoldtTwist]
  rw [he, modFiveTwistedPsi]
  apply sum_congr rfl
  intro n hn
  simp only [modFiveMangoldtTwist, mul_comm]


theorem modFive_unsmoothing_bound (χ : DirichletCharacter ℂ 5) {x : ℝ}
    (hx : 0 < x) {m : ℕ} (hm : 0 < m) :
    ‖modFiveTwistedPsi χ x‖ ≤
      ((x + m) * ‖modFiveSmoothedPsi χ (x + m)‖ +
        x * ‖modFiveSmoothedPsi χ x‖ + (m : ℝ) ^ 2 * Real.log (x + m)) / m := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have he := modFive_smoothed_difference χ hx m
  have halg : (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n) =
      (((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m) -
        (x : ℂ) * modFiveSmoothedPsi χ x) -
      ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
    linear_combination -he
  rw [modFive_twistedPsi_sum]
  apply (le_div_iff₀ hmp).mpr
  calc
    _ = ‖(m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, modFiveMangoldtTwist χ n)‖ := by
      rw [norm_mul, Complex.norm_natCast]
      ring
    _ ≤ ‖((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m) -
        (x : ℂ) * modFiveSmoothedPsi χ x‖ +
      ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        modFiveMangoldtTwist χ n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := by
      rw [halg]
      exact norm_sub_le _ _
    _ ≤ (‖((x + m : ℝ) : ℂ) * modFiveSmoothedPsi χ (x + m)‖ +
        ‖(x : ℂ) * modFiveSmoothedPsi χ x‖) + (m : ℝ) ^ 2 * Real.log (x + m) :=
      (add_le_add) (norm_sub_le _ _) (modFive_smoothed_remainder χ hx m)
    _ = _ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx,
        abs_of_pos (by positivity : 0 < x + (m : ℝ))]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFiveUnsmoothingScale.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Filter

lemma modFive_nonnat_add {x : ℝ} (hx : 0 ≤ x)
    (hxn : ∀ n : ℕ, x ≠ (n : ℝ)) (m : ℕ) :
    ∀ n : ℕ, x + m ≠ (n : ℝ) := by
  intro n he
  have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ n by linarith)
  apply hxn (n - m)
  rw [Nat.cast_sub hmn]
  linarith

lemma modFive_unsmoothing_numeric (χ : DirichletCharacter ℂ 5)
    {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) {m : ℕ} (hm : 0 < m)
    (hmlow : x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤ m)
    (hmhigh : (m : ℝ) ≤ 2 * (x * Real.exp (-(c / 2) * Real.sqrt (Real.log x))))
    (hsx : ‖modFiveSmoothedPsi χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)))
    (hsy : ‖modFiveSmoothedPsi χ (x + m)‖ ≤
      (x + m) * Real.exp (-c * Real.sqrt (Real.log (x + m)))) :
    ‖modFiveTwistedPsi χ x‖ ≤
      x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
  let S := Real.sqrt (Real.log x)
  let E := Real.exp (-c * S)
  let e := Real.exp (-(c / 2) * S)
  let v := x * e
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hep : 0 < e := Real.exp_pos _
  have hvp : 0 < v := mul_pos hxp hep
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith : -(c / 2) ≤ 0) hS)
  have hm2 : (m : ℝ) ≤ 2 * x := hmhigh.trans (by
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hxp.le he1) (by norm_num))
  have hy3 : x + (m : ℝ) ≤ 3 * x := by linarith
  have hyp : 0 < x + (m : ℝ) := by positivity
  have hlog : Real.log (x + m) ≤ Real.log (3 * x) :=
    Real.log_le_log hyp hy3
  have hlognonneg : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hSmono : S ≤ Real.sqrt (Real.log (x + m)) :=
    Real.sqrt_le_sqrt (Real.log_le_log hxp (le_add_of_nonneg_right (Nat.cast_nonneg m)))
  have hEmono : Real.exp (-c * Real.sqrt (Real.log (x + m))) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hSmono (neg_nonpos.mpr hc.le)
  have hybound : ‖modFiveSmoothedPsi χ (x + m)‖ ≤ (x + m) * E :=
    hsy.trans (mul_le_mul_of_nonneg_left hEmono hyp.le)
  have hquad : (x + (m : ℝ)) ^ 2 ≤ 9 * x ^ 2 := by nlinarith
  have hnum : (x + m) * ‖modFiveSmoothedPsi χ (x + m)‖ +
      x * ‖modFiveSmoothedPsi χ x‖ ≤ 10 * x ^ 2 * E := by
    have hyb := mul_le_mul_of_nonneg_left hybound hyp.le
    have hxb := mul_le_mul_of_nonneg_left hsx hxp.le
    have hqb := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-c * S)).le
    change x * ‖modFiveSmoothedPsi χ x‖ ≤ x * (x * E) at hxb
    nlinarith
  have hupper := modFive_unsmoothing_bound χ hxp hm
  have hquot : 10 * x ^ 2 * E / (m : ℝ) ≤ 10 * x ^ 2 * E / v :=
    div_le_div_of_nonneg_left (by dsimp [E]; positivity) hvp hmlow
  have htail : (m : ℝ) * Real.log (x + m) ≤ 2 * v * Real.log (3 * x) := by
    calc
      _ ≤ (m : ℝ) * Real.log (3 * x) := mul_le_mul_of_nonneg_left hlog hmp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hmhigh hlognonneg
  have hEe : E = e ^ 2 := by
    dsimp [E, e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (10 * x ^ 2 * E + (m : ℝ) ^ 2 * Real.log (x + m)) / m :=
      hupper.trans (div_le_div_of_nonneg_right (add_le_add hnum le_rfl) hmp.le)
    _ = 10 * x ^ 2 * E / m + (m : ℝ) * Real.log (x + m) := by
      field_simp
    _ ≤ 10 * x ^ 2 * E / v + 2 * v * Real.log (3 * x) := add_le_add hquot htail
    _ = _ := by
      change 10 * x ^ 2 * E / v + 2 * v * Real.log (3 * x) =
        x * (10 + 2 * Real.log (3 * x)) * e
      rw [hEe]
      dsimp [v]
      field_simp

lemma modFive_unsmoothing_scale (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ∧
      (10 + 2 * Real.log (3 * x)) *
        Real.exp (-(c / 4) * Real.sqrt (Real.log x)) ≤ 1 := by
  have hp := modFive_perron_polynomial_absorption 16 (c / 4) (by positivity)
  have hs := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
    ((eventually_ge_atTop (max 1 (c / 2))).and hp)
  filter_upwards [hs, eventually_ge_atTop (1 : ℝ)] with x h hx
  let S := Real.sqrt (Real.log x)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hS1 : 1 ≤ S := (le_max_left _ _).trans h.1
  have hSc : c / 2 ≤ S := (le_max_right _ _).trans h.1
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg hx)
  constructor
  · have he : x * Real.exp (-(c / 2) * S) = Real.exp (S ^ 2 - (c / 2) * S) := by
      rw [hSsq, sub_eq_add_neg, Real.exp_add, Real.exp_log hxp]
      congr 1
      ring_nf
    change 1 ≤ x * Real.exp (-(c / 2) * S)
    rw [he]
    apply Real.one_le_exp
    nlinarith [mul_nonneg hS0 (sub_nonneg.mpr hSc)]
  · have hlog3 : Real.log 3 ≤ 2 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hcoef : 10 + 2 * Real.log (3 * x) ≤ 16 * S ^ 2 := by
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hxp.ne']
      nlinarith [sq_nonneg (S - 1)]
    have he : Real.exp (-(c / 4) * S) ≤ Real.exp (1 - (c / 4) * S) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul hcoef he (Real.exp_pos _).le (by positivity)).trans h.2


theorem modFive_unsmoothed_decay_nonnat : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      (∀ n : ℕ, x ≠ (n : ℝ)) →
      ‖modFiveTwistedPsi χ x‖ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hs⟩ := modFive_smoothed_decay
  obtain ⟨X, hX⟩ := eventually_atTop.mp hs
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ),
    modFive_unsmoothing_scale c hc] with x hxX hx hscale χ hχ hxnat
  let S := Real.sqrt (Real.log x)
  let v := x * Real.exp (-(c / 2) * S)
  let m := ⌈v⌉₊
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hv1 : 1 ≤ v := hscale.1
  have hvp : 0 < v := zero_lt_one.trans_le hv1
  have hmlo : v ≤ (m : ℝ) := Nat.le_ceil v
  have hm : 0 < m := by
    have hmp : 0 < (m : ℝ) := hvp.trans_le hmlo
    exact_mod_cast hmp
  have hmhi : (m : ℝ) ≤ 2 * v := by
    have hh : (m : ℝ) < v + 1 := Nat.ceil_lt_add_one hvp.le
    linarith
  have hys : X ≤ x + (m : ℝ) :=
    hxX.trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have hnum := modFive_unsmoothing_numeric χ hx hc hm hmlo hmhi
    (hX x hxX χ hχ hxnat)
    (hX (x + m) hys χ hχ (modFive_nonnat_add (by linarith) hxnat m))
  have he : x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * S) =
      (x * Real.exp (-(c / 4) * S)) *
        ((10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 4) * S)) := by
    have harg : -(c / 2) * S = -(c / 4) * S + -(c / 4) * S := by ring
    rw [harg, Real.exp_add]
    ring
  apply hnum.trans
  change x * (10 + 2 * Real.log (3 * x)) * Real.exp (-(c / 2) * S) ≤ _
  rw [he]
  exact (mul_le_mul_of_nonneg_left hscale.2 (by positivity)).trans_eq (mul_one _)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/ModFivePsiDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Filter

lemma modFive_half_cutoff_nonnat (N : ℕ) :
    ∀ n : ℕ, (N : ℝ) + 1 / 2 ≠ (n : ℝ) := by
  intro n he
  have hh : (2 : ℝ) * (N : ℝ) + 1 = 2 * (n : ℝ) := by linarith
  have hn : 2 * N + 1 = 2 * n := by exact_mod_cast hh
  omega

lemma modFive_half_cutoff_floor (N : ℕ) :
    ⌊(N : ℝ) + 1 / 2⌋₊ = N := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor <;> linarith

lemma modFive_half_cutoff_geometry {x : ℝ} (hx : 4 ≤ x) :
    x / 2 ≤ (⌊x⌋₊ : ℝ) + 1 / 2 ∧
    (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x ∧
    Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log ((⌊x⌋₊ : ℝ) + 1 / 2)) := by
  have hxp : 0 < x := by linarith
  have hfloor := Nat.floor_le hxp.le
  have hfloorlt := Nat.lt_floor_add_one x
  have htlow : x / 2 ≤ (⌊x⌋₊ : ℝ) + 1 / 2 := by linarith
  have hthi : (⌊x⌋₊ : ℝ) + 1 / 2 ≤ 2 * x := by linarith
  refine ⟨htlow, hthi, ?_⟩
  have htp : 0 < (⌊x⌋₊ : ℝ) + 1 / 2 := by positivity
  have hlogx : 2 * Real.log 2 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  have hlogt : Real.log x - Real.log 2 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < x / 2) htlow
    rwa [Real.log_div hxp.ne' (by norm_num)] at hh
  have hlogtnonneg : 0 ≤ Real.log ((⌊x⌋₊ : ℝ) + 1 / 2) :=
    Real.log_nonneg (by linarith)
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hlogtnonneg, div_pow, Real.sq_sqrt (Real.log_nonneg (by linarith))]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  norm_num
  linarith

theorem modFive_nonprincipal_psi_decay : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ x : ℝ in atTop, ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 →
      ‖modFiveTwistedPsi χ x‖ ≤ 2 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc, hbound⟩ := modFive_unsmoothed_decay_nonnat
  obtain ⟨X, hX⟩ := eventually_atTop.mp hbound
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (2 * X))] with x hx χ hχ
  have hx4 : 4 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨htlow, hthi, hroot⟩ := modFive_half_cutoff_geometry hx4
  let t := (⌊x⌋₊ : ℝ) + 1 / 2
  have htX : X ≤ t := by
    have hlarge : 2 * X ≤ x := (le_max_right _ _).trans hx
    dsimp [t]
    linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hsum : modFiveTwistedPsi χ t = modFiveTwistedPsi χ x := by
    simp only [modFiveTwistedPsi, t, modFive_half_cutoff_floor]
  have hm := hX t htX χ hχ (modFive_half_cutoff_nonnat ⌊x⌋₊)
  rw [hsum] at hm
  have he : Real.exp (-c * Real.sqrt (Real.log t)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonpos_left hroot (neg_nonpos.mpr hc.le)
    dsimp [t] at *
    nlinarith
  exact hm.trans (mul_le_mul hthi he (Real.exp_pos _).le (by linarith))

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/PrimePartialSummation.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def partialCoefficientSum (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, c n

theorem centered_partial_summation (c : ℕ → ℝ) (α a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - α * (∫ t in a..b, f t) =
      f b * (partialCoefficientSum c b - α * b) -
      f a * (partialCoefficientSum c a - α * a) -
      ∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t) := by
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hfi : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    hdf.intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun t => deriv f t * t) volume a b :=
    hdfi.mul_continuousOn continuous_id.continuousOn
  have hsum : IntervalIntegrable
      (fun t => deriv f t * partialCoefficientSum c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc c ha
      (hdf.integrableOn_Icc)
  have hAbel := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  change (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) =
    f b * partialCoefficientSum c b - f a * partialCoefficientSum c a -
      ∫ t in a..b, deriv f t * partialCoefficientSum c t at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x (_ : x ∈ Set.uIcc a b) => hasDerivAt_id x) hdfi intervalIntegrable_const
  simp only [id_eq] at hparts
  have hsplit : (∫ t in a..b, deriv f t * t + f t * 1) =
      (∫ t in a..b, deriv f t * t) + ∫ t in a..b, f t := by
    simp only [mul_one]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t * (partialCoefficientSum c t - α * t)) =
      (∫ t in a..b, deriv f t * partialCoefficientSum c t) -
        α * (∫ t in a..b, deriv f t * t) := by
    simp only [mul_sub, show ∀ t, deriv f t * (α * t) = α * (deriv f t * t) by
      intro t; ring]
    rw [intervalIntegral.integral_sub hsum (hdmain.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [herr, hAbel]
  linear_combination -α * hparts

theorem modFive_centered_partial_summation (one : Bool) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * modFiveLogWeight one n) -
        modFiveDensity one * (∫ t in a..b, f t) =
      f b * (modFiveTheta one b - modFiveDensity one * b) -
      f a * (modFiveTheta one a - modFiveDensity one * a) -
      ∫ t in a..b, deriv f t * (modFiveTheta one t - modFiveDensity one * t) :=
  centered_partial_summation (modFiveLogWeight one) (modFiveDensity one) a b ha hab f hf hdf

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPrimePartialSummation.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def halaszPrimeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) / n else 0

lemma halasz_prime_weight_prefix (x : ℝ) :
    partialCoefficientSum halaszPrimeWeight x =
      ∑ p ∈ sievePrimesUpTo x, Real.log (p : ℝ) / p := by
  have he : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by ext n; simp
  simp only [partialCoefficientSum, he, sievePrimesUpTo, halaszPrimeWeight, sum_filter]

lemma halasz_prime_weight_band (f : ℝ → ℝ) {a b : ℝ} :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * halaszPrimeWeight n := by
  have he : mrtPrimeBand a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext n
    simp only [mrtPrimeBand, sievePrimesUpTo, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
    by_cases hn : n.Prime <;> simp [hn, not_le, and_comm]
  rw [he, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Prime <;> simp [halaszPrimeWeight, hn]

theorem halasz_prime_partial_summation (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ p ∈ mrtPrimeBand a b, f p * (Real.log (p : ℝ) / p)) -
        (∫ t in a..b, f t / t) =
      f b * (partialCoefficientSum halaszPrimeWeight b - Real.log b) -
      f a * (partialCoefficientSum halaszPrimeWeight a - Real.log a) -
      ∫ t in a..b, deriv f t *
        (partialCoefficientSum halaszPrimeWeight t - Real.log t) := by
  have hxn : ∀ x ∈ Set.Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
  have hclog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  have hfc : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b := hdf.intervalIntegrable_of_Icc hab
  have hlogi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
    (continuousOn_id.inv₀ hxn).intervalIntegrable_of_Icc hab
  have hfi : IntervalIntegrable (fun x => f x / x) volume a b :=
    (hfc.div continuousOn_id hxn).intervalIntegrable_of_Icc hab
  have hdmain : IntervalIntegrable (fun x => deriv f x * Real.log x) volume a b :=
    (hdf.mul hclog).intervalIntegrable_of_Icc hab
  have hsum : IntervalIntegrable
      (fun t => deriv f t * partialCoefficientSum halaszPrimeWeight t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact integrableOn_mul_sum_Icc halaszPrimeWeight ha.le hdf.integrableOn_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul halaszPrimeWeight ha.le hab hf
    hdf.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab, ← halasz_prime_weight_band f] at hAbel
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x hx => (hf x (by simpa [Set.uIcc_of_le hab] using hx)).hasDerivAt)
    (fun x hx => Real.hasDerivAt_log (hxn x (by simpa [Set.uIcc_of_le hab] using hx)))
    hdfi hlogi
  have hsplit : (∫ t in a..b, deriv f t * Real.log t + f t * t⁻¹) =
      (∫ t in a..b, deriv f t * Real.log t) + ∫ t in a..b, f t / t := by
    simp only [← div_eq_mul_inv]
    exact intervalIntegral.integral_add hdmain hfi
  rw [hsplit] at hparts
  have herr : (∫ t in a..b, deriv f t *
      (partialCoefficientSum halaszPrimeWeight t - Real.log t)) =
      (∫ t in a..b, deriv f t * partialCoefficientSum halaszPrimeWeight t) -
      ∫ t in a..b, deriv f t * Real.log t := by
    simp only [mul_sub]
    exact intervalIntegral.integral_sub hsum hdmain
  rw [herr, hAbel]
  dsimp [partialCoefficientSum] at *
  linarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszDenominatorCalculus.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open MeasureTheory

noncomputable def halaszDenominatorWeight (X x : ℝ) : ℝ :=
  (Real.log X - Real.log x)⁻¹

lemma halasz_log_gap_pos {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    0 < Real.log X - Real.log x := sub_pos.mpr (Real.log_lt_log hx hxX)

lemma halasz_denominator_hasDerivAt {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (halaszDenominatorWeight X)
      (x⁻¹ / (Real.log X - Real.log x) ^ 2) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := hg.inv (ne_of_gt (halasz_log_gap_pos hx hxX))
  convert hd using 1
  · rfl
  · simp only [Pi.sub_apply, zero_sub, neg_neg]

lemma halasz_denominator_primitive {X x : ℝ} (hx : 0 < x) (hxX : x < X) :
    HasDerivAt (fun y => -Real.log (Real.log X - Real.log y))
      (halaszDenominatorWeight X x / x) x := by
  have hg := (hasDerivAt_const x (Real.log X)).sub (Real.hasDerivAt_log hx.ne')
  have hd := ((Real.hasDerivAt_log (ne_of_gt (halasz_log_gap_pos hx hxX))).comp x hg).neg
  convert hd using 1
  · rfl
  · simp only [zero_sub, halaszDenominatorWeight]
    ring

lemma halasz_denominator_deriv_continuous {X a b : ℝ} (ha : 0 < a)
    (hbX : b < X) : ContinuousOn (deriv (halaszDenominatorWeight X)) (Set.Icc a b) := by
  have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
    (halasz_log_gap_pos (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
  apply ContinuousOn.congr (f := fun x => x⁻¹ / (Real.log X - Real.log x) ^ 2)
  · exact (continuousOn_id.inv₀ hxn).div
      ((continuousOn_const.sub hlog).pow 2) (fun x hx => pow_ne_zero 2 (hgap x hx))
  · intro x hx
    exact (halasz_denominator_hasDerivAt (ha.trans_le hx.1) (hx.2.trans_lt hbX)).deriv

lemma halasz_denominator_integral {X a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbX : b < X) :
    (∫ t in a..b, halaszDenominatorWeight X t / t) =
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) := by
  have hf : ContinuousOn (fun t => halaszDenominatorWeight X t / t) (Set.Icc a b) := by
    have hxn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
    have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log X - Real.log x ≠ 0 :=
      (halasz_log_gap_pos (ha.trans_le hx.1) (hx.2.trans_lt hbX)).ne'
    have hlog : ContinuousOn Real.log (Set.Icc a b) :=
      fun x hx => (Real.continuousAt_log (hxn x hx)).continuousWithinAt
    exact ((continuousOn_const.sub hlog).inv₀ hgap).div continuousOn_id hxn
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => halasz_denominator_primitive
      (ha.trans_le (show x ∈ Set.Icc a b from by simpa [Set.uIcc_of_le hab] using hx).1)
      ((show x ∈ Set.Icc a b from by simpa [Set.uIcc_of_le hab] using hx).2.trans_lt hbX))
    (hf.intervalIntegrable_of_Icc hab)
  linarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszDenominatorMass.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma halasz_denominator_prime_error {X a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbX : b < X) :
    (∑ p ∈ mrtPrimeBand a b,
      halaszDenominatorWeight X p * (Real.log (p : ℝ) / p)) ≤
      Real.log (Real.log X - Real.log a) - Real.log (Real.log X - Real.log b) +
        2 * halaszMertensConstant * halaszDenominatorWeight X b := by
  let w := halaszDenominatorWeight X
  let E := fun x => partialCoefficientSum halaszPrimeWeight x - Real.log x
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hxpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha0.trans_le hx.1
  have hxX (x : ℝ) (hx : x ∈ Set.Icc a b) : x < X := hx.2.trans_lt hbX
  have hwpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 ≤ w x :=
    inv_nonneg.mpr (halasz_log_gap_pos (hxpos x hx) (hxX x hx)).le
  have hE (x : ℝ) (hx : x ∈ Set.Icc a b) : |E x| ≤ halaszMertensConstant := by
    dsimp [E]
    rw [halasz_prime_weight_prefix]
    exact halasz_prime_prefix_mass (ha.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt w (deriv w x) x :=
    (halasz_denominator_hasDerivAt (hxpos x hx) (hxX x hx)).differentiableAt.hasDerivAt
  have hdc : ContinuousOn (deriv w) (Set.Icc a b) :=
    halasz_denominator_deriv_continuous ha0 hbX
  have hdi : IntervalIntegrable (deriv w) volume a b := hdc.intervalIntegrable_of_Icc hab
  have hint : (∫ x in a..b, deriv w x) = w b - w a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd x (by simpa [Set.uIcc_of_le hab] using hx)) hdi
  have hi : |∫ x in a..b, deriv w x * E x| ≤ halaszMertensConstant * (w b - w a) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun x => deriv w x * E x) (g := fun x => halaszMertensConstant * deriv w x) hab
      (Filter.Eventually.of_forall (fun x hx => by
        have hxi : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2⟩
        have hd0 : 0 ≤ deriv w x := by
          rw [(halasz_denominator_hasDerivAt (hxpos x hxi) (hxX x hxi)).deriv]
          exact div_nonneg (inv_nonneg.mpr (hxpos x hxi).le) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hE x hxi) hd0))
      (hdi.const_mul halaszMertensConstant)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hint] at hb
    exact hb
  have hAbel := halasz_prime_partial_summation a b ha0 hab w
    (fun x hx => (hd x hx).differentiableAt) hdc
  rw [halasz_denominator_integral ha0 hab hbX] at hAbel
  change _ = w b * E b - w a * E a - _ at hAbel
  have heb := mul_le_mul_of_nonneg_left (abs_le.mp (hE b ⟨hab, le_rfl⟩)).2
    (hwpos b ⟨hab, le_rfl⟩)
  have hea := mul_le_mul_of_nonneg_left (abs_le.mp (hE a ⟨le_rfl, hab⟩)).1
    (hwpos a ⟨le_rfl, hab⟩)
  have hilow := (abs_le.mp hi).1
  dsimp [w] at *
  linarith

theorem halasz_denominator_prime_mass {X L : ℝ} (hL : 1 ≤ L) (hLX : L ≤ X / 2) :
    (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) ≤
      Real.log (Real.log X) - Real.log (Real.log 2) +
        2 * halaszMertensConstant / Real.log 2 := by
  have hX : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hhX : X / 2 < X := by linarith
  have he : Real.log X - Real.log (X / 2) = Real.log 2 := by
    rw [Real.log_div hX0.ne' (by norm_num)]
    ring
  have hgap := halasz_log_gap_pos hL0 (lt_of_le_of_lt hLX hhX)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hmain := Real.log_le_log hgap (show Real.log X - Real.log L ≤ Real.log X by linarith)
  have hb := halasz_denominator_prime_error hL hLX hhX
  have hsum : (∑ p ∈ mrtPrimeBand L (X / 2),
      Real.log (p : ℝ) / ((p : ℝ) * Real.log (X / p))) =
      ∑ p ∈ mrtPrimeBand L (X / 2),
        halaszDenominatorWeight X p * (Real.log (p : ℝ) / p) := by
    apply sum_congr rfl
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mrtPrimeBand_prime hp).pos
    rw [Real.log_div hX0.ne' hp0.ne', halaszDenominatorWeight]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hsum]
  dsimp [halaszDenominatorWeight]
  simp only [halaszDenominatorWeight, he, ← div_eq_mul_inv] at hb
  linarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszDoubleMean.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

noncomputable def halaszDenominatorConstant : ℝ :=
  -Real.log (Real.log 2) + 2 * halaszMertensConstant / Real.log 2

theorem halasz_double_mean_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszDoubleConvolution f N L‖ + (N : ℝ) *
        (Real.log L + Real.log 2 + 3 * halaszMertensConstant +
          halaszPrimePowerConstant + 1 + halaszInnerErrorConstant *
            (Real.log (Real.log N) + halaszDenominatorConstant)) := by
  have hmass := halasz_denominator_prime_mass hL hLN
  have hm := halasz_double_convolution_error f hf hmul N hL
  have hC : 0 ≤ halaszInnerErrorConstant * (N : ℝ) :=
    mul_nonneg halaszInnerErrorConstant_nonneg (Nat.cast_nonneg _)
  have herr : ‖halaszPrimeBandConvolution f N L ((N : ℝ) / 2) -
      halaszDoubleConvolution f N L‖ ≤
      halaszInnerErrorConstant * (N : ℝ) *
        (Real.log (Real.log N) + halaszDenominatorConstant) := by
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [halaszDenominatorConstant, sub_eq_add_neg, add_assoc] using hmass
  have hn := norm_add_le (halaszDoubleConvolution f N L)
    (halaszPrimeBandConvolution f N L ((N : ℝ) / 2) - halaszDoubleConvolution f N L)
  rw [add_sub_cancel] at hn
  have ht := halasz_truncated_convolution_mean_bound f hf hmul N hL hLN
  nlinarith

noncomputable def halaszDoubleErrorConstant : ℝ :=
  4 + (Real.log 2 + 3 * halaszMertensConstant + halaszPrimePowerConstant + 1) +
    halaszInnerErrorConstant * (1 + |halaszDenominatorConstant|)

lemma halaszDoubleErrorConstant_nonneg : 0 ≤ halaszDoubleErrorConstant := by
  have hm := halaszMertensConstant_nonneg
  have hp := halaszPrimePowerConstant_nonneg
  have hi := halaszInnerErrorConstant_nonneg
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold halaszDoubleErrorConstant
  positivity

theorem halasz_double_mean_log_fourth (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hlog : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hL : 1 ≤ Real.log (N : ℝ) ^ 4)
    (hLN : Real.log (N : ℝ) ^ 4 ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszDoubleConvolution f N (Real.log (N : ℝ) ^ 4)‖ +
        halaszDoubleErrorConstant * (N : ℝ) * Real.log (Real.log N) := by
  have hb := halasz_double_mean_bound f hf hmul N hL hLN
  have hpow : Real.log (Real.log (N : ℝ) ^ 4) = 4 * Real.log (Real.log (N : ℝ)) := by
    rw [Real.log_pow]
    norm_num
  rw [hpow] at hb
  have hA : 0 ≤ Real.log 2 + 3 * halaszMertensConstant + halaszPrimePowerConstant + 1 := by
    have hm := halaszMertensConstant_nonneg
    have hp := halaszPrimePowerConstant_nonneg
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hi := halaszInnerErrorConstant_nonneg
  have hsmall := mul_le_mul_of_nonneg_left hlog hA
  have hD : halaszDenominatorConstant ≤ |halaszDenominatorConstant| *
      Real.log (Real.log (N : ℝ)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog)
  have hprod := mul_le_mul_of_nonneg_left hD hi
  have hscalar : 4 * Real.log (Real.log (N : ℝ)) + Real.log 2 +
      3 * halaszMertensConstant + halaszPrimePowerConstant + 1 +
      halaszInnerErrorConstant * (Real.log (Real.log N) + halaszDenominatorConstant) ≤
      halaszDoubleErrorConstant * Real.log (Real.log N) := by
    unfold halaszDoubleErrorConstant
    nlinarith
  have hmulN := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith


theorem halasz_double_mean_log_sixteenth (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) (hlog : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hL : 1 ≤ Real.log (N : ℝ) ^ 16)
    (hLN : Real.log (N : ℝ) ^ 16 ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszDoubleConvolution f N (Real.log (N : ℝ) ^ 16)‖ +
        (halaszDoubleErrorConstant + 12) * (N : ℝ) * Real.log (Real.log N) := by
  have hb := halasz_double_mean_bound f hf hmul N hL hLN
  have hpow : Real.log (Real.log (N : ℝ) ^ 16) = 16 * Real.log (Real.log (N : ℝ)) := by
    rw [Real.log_pow]
    norm_num
  rw [hpow] at hb
  have hA : 0 ≤ Real.log 2 + 3 * halaszMertensConstant + halaszPrimePowerConstant + 1 := by
    have hm := halaszMertensConstant_nonneg
    have hp := halaszPrimePowerConstant_nonneg
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hi := halaszInnerErrorConstant_nonneg
  have hsmall := mul_le_mul_of_nonneg_left hlog hA
  have hD : halaszDenominatorConstant ≤ |halaszDenominatorConstant| *
      Real.log (Real.log (N : ℝ)) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog)
  have hprod := mul_le_mul_of_nonneg_left hD hi
  have hscalar : 16 * Real.log (Real.log (N : ℝ)) + Real.log 2 +
      3 * halaszMertensConstant + halaszPrimePowerConstant + 1 +
      halaszInnerErrorConstant * (Real.log (Real.log N) + halaszDenominatorConstant) ≤
      (halaszDoubleErrorConstant + 12) * Real.log (Real.log N) := by
    unfold halaszDoubleErrorConstant
    nlinarith
  have hmulN := mul_le_mul_of_nonneg_left hscalar (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  nlinarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszBandWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_prime_set_mass_le {Y : ℝ} (hY : 1 ≤ Y) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Y) :
    (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ Real.log Y + halaszMertensConstant := by
  have hsub : Q ⊆ sievePrimesUpTo Y := by
    intro q hq
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by linarith)).mpr (hQ q hq).2),
      (hQ q hq).1⟩
  exact (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => Real.log (q : ℝ) / q)
    hsub (fun q hq _ => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (sievePrimesUpTo_prime Y q hq).one_le))
      (Nat.cast_nonneg _))).trans (halasz_prime_prefix_mass_le hY)

theorem halasz_band_mean_square_weights : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (X v : ℝ), 0 < X → Real.log 2 ≤ v →
    ∀ (P Q : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) →
      (∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v)) →
      Real.sqrt (∑ p ∈ P, ‖f p / (Real.log (X / p) : ℂ)‖ ^ 2 *
        (Real.log (p : ℝ) / p)) *
        Real.sqrt (∑ q ∈ Q, ‖f q‖ ^ 2 * (Real.log (q : ℝ) / q)) ≤ K := by
  let C₁ := 1 + 2 * halaszMertensConstant / Real.log 2
  let C₂ := 2 + halaszMertensConstant / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := halaszMertensConstant_nonneg
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨Real.sqrt (C₁ * C₂), Real.sqrt_pos.mpr (mul_pos hC₁ hC₂), ?_⟩
  intro f hf X v hX hv P Q hP hQ
  have hv0 : 0 < v := htwo.trans_le hv
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => (hQ q hq).1
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ C₁ * v :=
    halasz_log_band_mass_linear hX hv P hP
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ C₂ * v := by
    have hm := halasz_prime_set_mass_le (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQ
    rw [Real.log_exp] at hm
    have hh := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ halaszMertensConstant / Real.log 2 from div_nonneg hM htwo.le)
    rw [div_mul_cancel₀ _ htwo.ne'] at hh
    dsimp [C₂]
    linarith
  let A := ∑ p ∈ P, ‖f p / (Real.log (X / p) : ℂ)‖ ^ 2 * (Real.log (p : ℝ) / p)
  let B := ∑ q ∈ Q, ‖f q‖ ^ 2 * (Real.log (q : ℝ) / q)
  have hA0 : 0 ≤ A := sum_nonneg (fun p hp => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _)))
  have hB0 : 0 ≤ B := sum_nonneg (fun q hq => mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hQl q hq).one_le)) (Nat.cast_nonneg _)))
  have hA : A ≤ C₁ / v := by
    calc
      _ ≤ (v⁻¹) ^ 2 * ∑ p ∈ P, Real.log (p : ℝ) / p :=
        halasz_prime_coefficient_square_mass P _ hPl
          (fun p hp => halasz_adaptive_coefficient_bound f hf hv0 (hPl p hp).pos (hP p hp).2.1)
      _ ≤ (v⁻¹) ^ 2 * (C₁ * v) := mul_le_mul_of_nonneg_left hpMass (sq_nonneg _)
      _ = _ := by field_simp
  have hB : B ≤ C₂ * v := by
    have hb := halasz_prime_coefficient_square_mass Q f hQl (fun q hq => hf q (hQl q hq).pos)
    simpa only [one_pow, one_mul] using hb.trans (by simpa only [one_pow, one_mul] using hqMass)
  have hAB : A * B ≤ C₁ * C₂ := by
    calc
      _ ≤ (C₁ / v) * (C₂ * v) := mul_le_mul hA hB hB0 (by positivity)
      _ = _ := by field_simp
  have hs := Real.sqrt_le_sqrt hAB
  rw [Real.sqrt_mul hA0] at hs
  exact hs

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszGroupedBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

noncomputable def halaszGroupedDouble (f : ℕ → ℂ) (N : ℕ) (P : Finset ℕ) : ℂ :=
  ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * f p *
    (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))

lemma halasz_prime_convolution_trivial (f : ℕ → ℂ) (hf : OneBounded f)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖halaszPrimeConvolution f N‖ ≤ (N : ℝ) * (Real.log N + halaszMertensConstant) := by
  have hp := halasz_prime_set_bound f hf N ((Icc 1 N).filter Nat.Prime)
    (fun p hp => (mem_filter.mp hp).2)
  have hs : (Icc 1 N).filter Nat.Prime = sievePrimesUpTo (N : ℝ) := by
    ext p
    simp only [sievePrimesUpTo, Nat.floor_natCast, mem_filter, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  change ‖halaszPrimeConvolution f N‖ ≤ _ at hp
  rw [hs] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (halasz_prime_prefix_mass_le (by exact_mod_cast hN)) (Nat.cast_nonneg _))

lemma halasz_prime_convolution_div_log (f : ℕ → ℂ) (hf : OneBounded f)
    {M : ℕ} {y : ℝ} (hy : 2 ≤ y) (hMy : (M : ℝ) ≤ y) :
    ‖halaszPrimeConvolution f M / (Real.log y : ℂ)‖ ≤
      (1 + halaszMertensConstant / Real.log 2) * y := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hly : 0 < Real.log y := htwo.trans_le hlog
  have hMertens := halaszMertensConstant_nonneg
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hly]
  by_cases hM : M = 0
  · subst M
    simp only [halaszPrimeConvolution, Icc_eq_empty_of_lt (by omega : 0 < 1),
      filter_empty, sum_empty, norm_zero, zero_div]
    positivity
  · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM
    have hLM : Real.log (M : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hM)) hMy
    calc
      _ ≤ ((M : ℝ) * (Real.log M + halaszMertensConstant)) / Real.log y :=
        div_le_div_of_nonneg_right (halasz_prime_convolution_trivial f hf hM1) hly.le
      _ ≤ (y * (Real.log y + halaszMertensConstant)) / Real.log y := by
        apply div_le_div_of_nonneg_right _ hly.le
        exact mul_le_mul hMy (add_le_add hLM le_rfl)
          (add_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) hMertens) (by linarith)
      _ = (1 + halaszMertensConstant / Real.log y) * y := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hMertens htwo hlog)

theorem halasz_grouped_double_trivial : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℕ → ℂ), OneBounded f → ∀ (N : ℕ) (v : ℝ), 0 < N → Real.log 2 ≤ v →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      ‖halaszGroupedDouble f N P‖ ≤ C * N * v := by
  let K := 1 + halaszMertensConstant / Real.log 2
  let L := 1 + 2 * halaszMertensConstant / Real.log 2
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := halaszMertensConstant_nonneg
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨K * L, mul_pos hK hL, ?_⟩
  intro f hf N v hN hv P hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm := halasz_log_band_mass_linear hN0 hv P hP
  have hp (p : ℕ) (hp : p ∈ P) :
      ‖(Real.log (p : ℝ) : ℂ) * f p *
        (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))‖ ≤
        K * N * (Real.log (p : ℝ) / p) := by
    have hprime := (hP p hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hy : (2 : ℝ) ≤ (N : ℝ) / p :=
      (Real.log_le_log_iff (by norm_num) hy0).mp (hv.trans (hP p hp).2.1)
    have hquot : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le))]
    calc
      _ ≤ Real.log (p : ℝ) * 1 * (K * ((N : ℝ) / p)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf p hprime.pos) (by positivity))
          (halasz_prime_convolution_div_log f hf hy hquot) (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  calc
    _ ≤ ∑ p ∈ P, ‖(Real.log (p : ℝ) : ℂ) * f p *
        (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))‖ := norm_sum_le _ _
    _ ≤ K * N * ∑ p ∈ P, Real.log (p : ℝ) / p := by rw [mul_sum]; exact sum_le_sum hp
    _ ≤ K * N * (L * v) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszGroupedEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

theorem halasz_grouped_double_estimate : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (f : ℕ → ℂ), f 1 = 1 →
      (∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n) → OneBounded f →
    ∀ (N m : ℕ) (v T A W : ℝ), 2 ≤ N → 0 < m → m ≤ N → Real.log 2 ≤ v →
      B ≤ T → 0 ≤ A → 0 ≤ W →
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ) ∧
      v ≤ Real.log ((N : ℝ) / p) ∧ Real.log ((N : ℝ) / p) < 2 * v) →
      (∀ t ∈ Set.Icc (-T) T, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ A) →
      (∀ t : ℝ, ‖LSeries (halaszSmoothFunction f N) (1 + (t : ℂ) * I)‖ ≤ W) →
      ‖halaszGroupedDouble f N P‖ ≤ C * N * A +
        C * N * v * W / (((m : ℝ) / ((N : ℝ) + 1 / 2)) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
  obtain ⟨C₀, B, hC₀, hB, htriple⟩ := halasz_prime_triple_estimate
  obtain ⟨K, hK, hweights⟩ := halasz_band_mean_square_weights
  let U := 1 + 2 * halaszMertensConstant / Real.log 2
  let V := 2 + halaszMertensConstant / Real.log 2
  let C := 2 * C₀ * K + 80 * U * V
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM := halaszMertensConstant_nonneg
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, B, hC, hB, ?_⟩
  intro f hf1 hf hbound N m v T A W hN hm hmN hv hBT hA hW P hP hFA hFW
  let x : ℝ := (N : ℝ) + 1 / 2
  let Q := sievePrimesUpTo (Real.exp (2 * v))
  let a := fun p : ℕ => f p / (Real.log ((N : ℝ) / p) : ℂ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : 0 < x := by dsimp [x]; positivity
  have hxle : x ≤ 2 * N := by
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hv0 : 0 < v := htwo.trans_le hv
  have hT : 0 < T := lt_of_lt_of_le (by linarith : (0 : ℝ) < B) hBT
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmle : (m : ℝ) ≤ x := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    dsimp [x]
    linarith
  have hPl : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hPb : ∀ p ∈ P, p.Prime ∧ v ≤ Real.log ((N : ℝ) / p) ∧
      Real.log ((N : ℝ) / p) < 2 * v := fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩
  have hQl : ∀ q ∈ Q, q.Prime := fun q hq => sievePrimesUpTo_prime _ q hq
  have hQb : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ Real.exp (2 * v) := fun q hq =>
    ⟨hQl q hq, sievePrimesUpTo_le _ (Real.exp_pos _).le q hq⟩
  have hPsub : P ⊆ Icc 1 N := by
    intro p hp
    have he := (halasz_log_band_endpoints hN0 (hPl p hp) (hP p hp).2.2.1 (hP p hp).2.2.2).2
    have hdiv : (N : ℝ) / Real.exp v ≤ N :=
      div_le_self hN0.le (Real.one_le_exp_iff.mpr hv0.le)
    exact mem_Icc.mpr ⟨(hPl p hp).pos, by exact_mod_cast he.trans hdiv⟩
  have hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → q ∈ Q := by
    intro p hp q hq hqN
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPl p hp).pos
    have hcut : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    have hy0 : 0 < (N : ℝ) / p := div_pos hN0 hp0
    have hupper := (Real.log_lt_iff_lt_exp hy0).mp (hP p hp).2.2.2
    have hqr : (q : ℝ) ≤ Real.exp (2 * v) := (by exact_mod_cast hqN : (q : ℝ) ≤ ((N / p : ℕ) : ℝ)).trans
      (hcut.trans hupper.le)
    exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mpr hqr), hq⟩
  have ha : ∀ p ∈ P, ‖a p‖ ≤ v⁻¹ := fun p hp =>
    halasz_adaptive_coefficient_bound f hbound hv0 (hPl p hp).pos (hP p hp).2.2.1
  have hb : ∀ q ∈ Q, ‖f q‖ ≤ 1 := fun q hq => hbound q (hQl q hq).pos
  have hestimate := htriple f hf1 hf hbound N x T A W (v⁻¹) m hx hm hmle
    (modFive_half_cutoff_nonnat N) hBT hA hW (inv_nonneg.mpr hv0.le) P Q
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hQl a f ha hb hFA hFW
  have heqa : (fun p : ℕ => (Real.log (p : ℝ) : ℂ) * a p) =
      fun p : ℕ => (Real.log (p : ℝ) : ℂ) * f p / (Real.log ((N : ℝ) / p) : ℂ) := by
    funext p
    dsimp [a]
    ring
  rw [show ⌊x⌋₊ = N from modFive_half_cutoff_floor N, heqa,
    halasz_grouped_triple_prefix f N P Q hPsub hQl hcover] at hestimate
  have hweight := hweights f hbound N v hN0 hv P Q hPb hQb
  have hpMass : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U * v :=
    halasz_log_band_mass_linear hN0 hv P hPb
  have hqMass : (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ V * v := by
    have hq := halasz_prime_set_mass_le (Y := Real.exp (2 * v))
      (Real.one_le_exp_iff.mpr (by linarith)) Q hQb
    rw [Real.log_exp] at hq
    have hscale := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ halaszMertensConstant / Real.log 2 from div_nonneg hM htwo.le)
    rw [div_mul_cancel₀ _ htwo.ne'] at hscale
    dsimp [V]
    linarith
  have hp0 : 0 ≤ ∑ p ∈ P, Real.log (p : ℝ) / p := sum_nonneg (fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPl p hp).one_le)) (Nat.cast_nonneg _))
  have hq0 : 0 ≤ ∑ q ∈ Q, Real.log (q : ℝ) / q := sum_nonneg (fun q hq =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hQl q hq).one_le)) (Nat.cast_nonneg _))
  have hsmall : v⁻¹ * (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ U := by
    apply (mul_le_mul_of_nonneg_left hpMass (inv_nonneg.mpr hv0.le)).trans_eq
    field_simp
  have hprod : (v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
      (∑ q ∈ Q, Real.log (q : ℝ) / q) ≤ U * (V * v) :=
    mul_le_mul hsmall hqMass hq0 hU.le
  have hlog : Real.log (x + m) ^ 2 ≤ Real.log (3 * N) ^ 2 := by
    have hmr : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    apply pow_le_pow_left₀ (Real.log_nonneg (by dsimp [x]; linarith))
    exact Real.log_le_log (by positivity) (by dsimp [x]; linarith)
  have hcmain : 2 * C₀ * K ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 80 * U * V by positivity]
  have hctail : 80 * U * V ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 2 * C₀ * K by positivity]
  change ‖halaszGroupedDouble f N P‖ ≤ _ at hestimate ⊢
  calc
    _ ≤ _ := hestimate
    _ ≤ (C₀ * (2 * N) * A) * K +
        40 * (2 * N) * (U * (V * v)) * W / ((m / x) * T) +
        v⁻¹ * Real.log (3 * N) ^ 2 * m := by
      apply add_le_add
      · apply add_le_add
        · calc
            _ ≤ (C₀ * x * A) * K := mul_le_mul_of_nonneg_left hweight (by positivity)
            _ ≤ _ := by gcongr
        · calc
            _ = (40 * x * W / ((m / x) * T)) *
                ((v⁻¹ * ∑ p ∈ P, Real.log (p : ℝ) / p) *
                  (∑ q ∈ Q, Real.log (q : ℝ) / q)) := by ring
            _ ≤ (40 * x * W / ((m / x) * T)) * (U * (V * v)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
            _ ≤ (40 * (2 * N) * W / ((m / x) * T)) * (U * (V * v)) := by
              gcongr
            _ = _ := by ring
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hv0.le)) (Nat.cast_nonneg m)
    _ ≤ C * N * A + C * N * v * W / ((m / x) * T) +
        (m : ℝ) / v * Real.log (3 * N) ^ 2 := by
      have hfirst := mul_le_mul_of_nonneg_right hcmain (show 0 ≤ (N : ℝ) * A by positivity)
      have hlast := mul_le_mul_of_nonneg_right hctail
        (show 0 ≤ (N : ℝ) * v * W / ((m / x) * T) by positivity)
      ring_nf at hfirst hlast ⊢
      linarith

end TwoPointCorrelations

end OAI

end
