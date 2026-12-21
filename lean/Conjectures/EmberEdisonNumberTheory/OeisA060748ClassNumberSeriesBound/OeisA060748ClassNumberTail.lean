import Conjectures.EmberEdisonNumberTheory.OeisA060748ClassNumberSeriesBound.OeisA060748ClassNumberKernel
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

open Finset MeasureTheory Set

namespace Oeis.A060748

private theorem sum_divisor_count (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, k.divisors.card = ∑ d ∈ Finset.Ioc 0 n, n / d := by
  calc
    _ = ∑ k ∈ Finset.Ioc 0 n, ∑ d ∈ Finset.Ioc 0 n, if d ∣ k then 1 else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ioc.mp hk
      have hfilter : (Finset.Ioc 0 n).filter (fun d => d ∣ k) = k.divisors := by
        ext d
        rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
        exact ⟨fun x => ⟨x.2, hk'.1.ne'⟩,
          fun x => ⟨⟨Nat.pos_of_dvd_of_pos x.1 hk'.1,
            (Nat.le_of_dvd hk'.1 x.1).trans hk'.2⟩, x.1⟩⟩
      rw [← hfilter, Finset.card_filter]
    _ = ∑ d ∈ Finset.Ioc 0 n, ∑ k ∈ Finset.Ioc 0 n, if d ∣ k then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]

private theorem divisor_prefix_le {t : ℝ} (ht : 1 ≤ t) :
    ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, (n.divisors.card : ℝ) ≤ t * (1 + Real.log t) := by
  let N := ⌊t⌋₊
  have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by ext n; simp; omega
  have hcount : ∑ n ∈ Finset.Icc 0 N, (n.divisors.card : ℝ) =
      ∑ d ∈ Finset.Ioc 0 N, ((N / d : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Finset.sum_erase_add _ _
      (Finset.left_mem_Icc.mpr (Nat.zero_le N))]
    rw [Finset.Icc_erase_left, Nat.divisors_zero, Finset.card_empty, add_zero, sum_divisor_count]
  have hH : 0 ≤ (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [hcount]
  calc
    _ ≤ ∑ d ∈ Finset.Ioc 0 N, (N : ℝ) / d := Finset.sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (N : ℝ) * (harmonic N : ℝ) := by
      rw [hI, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv]
    _ ≤ t * (1 + Real.log t) :=
      mul_le_mul (Nat.floor_le (zero_le_one.trans ht)) (harmonic_floor_le_one_add_log t ht)
        hH (zero_le_one.trans ht)

private noncomputable def expWeight (a t : ℝ) := Real.exp (-a * t) / t

private noncomputable def expWeightDeriv (a t : ℝ) :=
  ((-a) * Real.exp (-a * t) * t - Real.exp (-a * t)) / t ^ 2

private noncomputable def tailEnvelope (a t : ℝ) :=
  Real.exp (-a * t) * (1 + Real.log t) + expWeight a t * (2 + Real.log t) / a

private theorem expWeight_hasDerivAt (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (expWeight a) (expWeightDeriv a t) t := by
  unfold expWeight expWeightDeriv
  have he := ((hasDerivAt_id t).const_mul (-a)).exp
  simpa only [mul_one, id_eq, mul_comm (Real.exp (-a * t)) (-a)]
    using he.fun_div (hasDerivAt_id t) ht

private theorem tailEnvelope_hasDerivAt {a t : ℝ} (ha : a ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (tailEnvelope a)
      (expWeightDeriv a t * (t * (1 + Real.log t)) -
        Real.exp (-a * t) * (1 + Real.log t) / (a * t ^ 2)) t := by
  have hExp : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
  have hLog₁ := (Real.hasDerivAt_log ht).const_add 1
  have hLog₂ := (Real.hasDerivAt_log ht).const_add 2
  have h := (hExp.fun_mul hLog₁).add (((expWeight_hasDerivAt a ht).fun_mul hLog₂).div_const a)
  change HasDerivAt (tailEnvelope a) _ t at h
  convert h using 1
  unfold expWeightDeriv expWeight
  field_simp [ha, ht]
  <;> ring

private theorem sum_expWeight_le {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hdiv : ∀ n, c n ≤ n.divisors.card)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, expWeight a n * c n ≤ tailEnvelope a M := by
  let S (t : ℝ) := ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n
  let D (t : ℝ) := expWeightDeriv a t
  let E (t : ℝ) := D t * (t * (1 + Real.log t)) -
    Real.exp (-a * t) * (1 + Real.log t) / (a * t ^ 2)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMN' : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (M : ℝ) N) : 0 < t := zero_lt_one.trans_le (hM'.trans ht.1)
  have hnonzero : ∀ t ∈ Set.Icc (M : ℝ) N, t ≠ 0 := fun t ht => (hpos t ht).ne'
  have hD : ContinuousOn D (Set.Icc (M : ℝ) N) := by
    unfold D expWeightDeriv
    exact ContinuousOn.div₀ (by fun_prop) (continuous_id.pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (hnonzero t ht))
  have hderiv : ∀ t ∈ Set.Icc (M : ℝ) N, deriv (expWeight a) t = D t :=
    fun t ht => (expWeight_hasDerivAt a (hnonzero t ht)).deriv
  have hdcont : ContinuousOn (deriv (expWeight a)) (Set.Icc (M : ℝ) N) := hD.congr hderiv
  have hdint : IntegrableOn (deriv (expWeight a)) (Set.Icc (M : ℝ) N) volume :=
    hdcont.integrableOn_compact isCompact_Icc
  have hE : ContinuousOn E (Set.Icc (M : ℝ) N) := by
    have hLog : ContinuousOn (fun t : ℝ => 1 + Real.log t) (Set.Icc (M : ℝ) N) :=
      continuousOn_const.add fun t ht => (Real.continuousAt_log (hnonzero t ht)).continuousWithinAt
    have hExp : Continuous (fun t : ℝ => Real.exp (-a * t)) := by fun_prop
    have hQuotient : ContinuousOn (fun t : ℝ => Real.exp (-a * t) * (1 + Real.log t) / (a * t ^ 2))
        (Set.Icc (M : ℝ) N) :=
      (hExp.continuousOn.mul hLog).div₀ (by fun_prop)
        (fun t ht => mul_ne_zero ha.ne' (pow_ne_zero 2 (hnonzero t ht)))
    exact (hD.mul (continuous_id.continuousOn.mul hLog)).sub hQuotient
  have hS (t : ℝ) (ht : 1 ≤ t) : S t ≤ t * (1 + Real.log t) :=
    (Finset.sum_le_sum fun _ _ => hdiv _).trans (divisor_prefix_le ht)
  have hprime : (∫ t in (M : ℝ)..N, E t) = tailEnvelope a N - tailEnvelope a M := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · rw [uIcc_of_le hMN']
      exact fun t ht => tailEnvelope_hasDerivAt ha.ne' (hnonzero t ht)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hMN').mpr
        (hE.integrableOn_compact isCompact_Icc)
  have hmajor : (∫ t in Set.Ioc (M : ℝ) N, E t) ≤
      ∫ t in Set.Ioc (M : ℝ) N, deriv (expWeight a) t * S t := by
    refine setIntegral_mono_on
      ((hE.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      ((integrableOn_mul_sum_Icc c (Nat.cast_nonneg M) hdint).mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc ?_
    intro t ht
    have ht₁ : 1 ≤ t := hM'.trans ht.1.le
    have hlog := Real.log_nonneg ht₁
    have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
    have hDneg : D t ≤ 0 := by
      unfold D expWeightDeriv
      have hp := (Real.exp_pos (-a * t)).le
      have hmul := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hp
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hmul ht₀.le).trans hp)) (sq_nonneg t)
    rw [hderiv t (Ioc_subset_Icc_self ht)]
    exact (sub_le_self _ (by positivity)).trans
      (mul_le_mul_of_nonpos_left (hS t ht₁) hDneg)
  rw [← intervalIntegral.integral_of_le hMN', hprime] at hmajor
  have hAbel := sum_mul_eq_sub_sub_integral_mul' c hMN
    (fun t ht => (expWeight_hasDerivAt a (hnonzero t ht)).differentiableAt) hdint
  have hN' : (1 : ℝ) ≤ N := hM'.trans hMN'
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have hStart : 0 ≤ expWeight a M * ∑ n ∈ Finset.Icc 0 M, c n :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg M)) (Finset.sum_nonneg fun n _ => hc n)
  have hEnd : expWeight a N * (∑ n ∈ Finset.Icc 0 N, c n) ≤ tailEnvelope a N := by
    have hSN := hS N hN'
    simp only [S, Nat.floor_natCast] at hSN
    have hlog := Real.log_nonneg hN'
    calc
      _ ≤ expWeight a N * (N * (1 + Real.log N)) :=
        mul_le_mul_of_nonneg_left hSN (div_nonneg (Real.exp_pos _).le hN₀.le)
      _ = Real.exp (-a * N) * (1 + Real.log N) := by unfold expWeight; field_simp
      _ ≤ _ := by
        unfold tailEnvelope expWeight
        exact le_add_of_nonneg_right (by positivity)
  change _ ≤ ∫ t in Set.Ioc (M : ℝ) N, deriv (expWeight a) t * S t at hmajor
  rw [hAbel]
  change _ - _ - (∫ t in Set.Ioc (M : ℝ) N, deriv (expWeight a) t * S t) ≤ _
  linarith only [hmajor, hStart, hEnd]

theorem class_number_partial_tail_le {a : ℝ} (ha : 0 < a) (c : ℕ → ℝ)
    (hc : ∀ n, |c n| ≤ n.divisors.card) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    (∑ n ∈ Finset.Ioc M N, |c n| *
      (Real.exp (-(a * n)) / (a * n) + (∫ t : ℝ in Set.Ioi (a * n), Real.exp (-t) / t))) ≤
      (2 / a) * Real.exp (-(a * M)) *
        (1 + Real.log M + (2 + Real.log M) / (a * M)) := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc M N, (2 / a) * (expWeight a n * |c n|) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn₀ : (0 : ℝ) < n := by exact_mod_cast ((Nat.zero_le M).trans_lt (Finset.mem_Ioc.mp hn).1)
      calc
        _ ≤ |c n| * (2 * (Real.exp (-(a * n)) / (a * n))) :=
          mul_le_mul_of_nonneg_left (class_number_kernel_le (mul_pos ha hn₀)) (abs_nonneg _)
        _ = _ := by unfold expWeight; rw [neg_mul]; field_simp <;> ring
    _ = (2 / a) * ∑ n ∈ Finset.Ioc M N, expWeight a n * |c n| := by rw [Finset.mul_sum]
    _ ≤ (2 / a) * tailEnvelope a M :=
      mul_le_mul_of_nonneg_left (sum_expWeight_le ha (fun n => |c n|)
        (fun _ => abs_nonneg _) hc hM hMN) (by positivity)
    _ = _ := by
      have hM₀ : (0 : ℝ) < M := by exact_mod_cast hM
      unfold tailEnvelope expWeight
      rw [neg_mul]
      field_simp
      <;> ring

end Oeis.A060748
