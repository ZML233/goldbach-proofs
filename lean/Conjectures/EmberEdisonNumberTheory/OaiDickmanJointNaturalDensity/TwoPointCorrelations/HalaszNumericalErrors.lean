import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTMeanSquare
import Mathlib.NumberTheory.LSeries.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.ModFivePerronInversion
import Mathlib.NumberTheory.EulerProduct.Basic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.HalaszInnerApproximation
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Erdos970 (VerticalIntegral VerticalIntegral')

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTDyadicMeanSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Finset
open scoped BigOperators

theorem mrt_dirichlet_mean_square_subset (S : Finset ℕ) {N : ℕ}
    (hS : S ⊆ Ioc 0 N) (a : ℕ → ℂ) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T,
      ‖mrtExponentialPolynomial S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2) ≤
      8 * Real.exp 1 * (T + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hrow : ∀ m ∈ S,
      (∑ n ∈ S, 2 * T /
        (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2)) ≤
          8 * (T + (N : ℝ)) := by
    intro m hm
    calc
      _ ≤ ∑ n ∈ Ioc 0 N, 2 * T /
          (1 + T ^ 2 * (-Real.log (m : ℝ) - -Real.log (n : ℝ)) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Ioc 0 N, 2 * T /
          (1 + T ^ 2 * (Real.log (m : ℝ) - Real.log (n : ℝ)) ^ 2) := by
        apply sum_congr rfl
        intro n _
        have he (a b : ℝ) : (-a - -b) ^ 2 = (a - b) ^ 2 := by ring
        simp only [he]
      _ ≤ _ := mrt_logarithmic_kernel_row hT (hS hm)
  calc
    _ ≤ Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / T) *
        ‖mrtExponentialPolynomial S a (fun n => -Real.log (n : ℝ)) t‖ ^ 2 :=
      mrt_unweighted_mean_square_le _ _ _ hT
    _ ≤ Real.exp 1 * (8 * (T + (N : ℝ)) * ∑ n ∈ S, ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mrt_weighted_mean_square_of_rows _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _ := by ring

noncomputable def mrtDyadicPolynomial (b : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  mrtExponentialPolynomial (Ioc N (2 * N))
    (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t

set_option maxHeartbeats 1200000 in
lemma mrt_line_one_term (b : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term b (1 + (t : ℂ) * Complex.I) n =
      b n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, neg_add,
    Complex.cpow_add _ _ hnC, Complex.cpow_neg_one,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  congr 1
  push_cast
  ring_nf

lemma mrtDyadicPolynomial_eq_LSeries (b : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    mrtDyadicPolynomial b N t =
      ∑ n ∈ Ioc N (2 * N), LSeries.term b (1 + (t : ℂ) * Complex.I) n := by
  unfold mrtDyadicPolynomial mrtExponentialPolynomial
  apply sum_congr rfl
  intro n hn
  exact (mrt_line_one_term b (by have := (mem_Ioc.mp hn).1; omega) t).symm


theorem mrt_dyadic_mean_square (b : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hb : ∀ n ∈ Ioc N (2 * N), ‖b n‖ ≤ 1) {T : ℝ} (hT : 0 < T) :
    (∫ t in -T..T, ‖mrtDyadicPolynomial b N t‖ ^ 2) ≤
      16 * Real.exp 1 * (T / (N : ℝ) + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : (∑ n ∈ Ioc N (2 * N), ‖b n / (n : ℂ)‖ ^ 2) ≤ (N : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ n ∈ Ioc N (2 * N), ((n : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
        rw [norm_div, Complex.norm_natCast]
        calc
          _ ≤ (1 / (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hb n hn) hn0.le) 2
          _ = _ := by simp
      _ ≤ (N : ℝ)⁻¹ - ((2 * N : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (α := ℝ) hN.ne' (by omega)
      _ ≤ _ := sub_le_self _ (by positivity)
  have hbound := mrt_dirichlet_mean_square_subset (Ioc N (2 * N))
    (N := 2 * N) (by
      intro n hn
      have hn' := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨by omega, hn'.2⟩)
    (fun n => b n / (n : ℂ)) hT
  change (∫ t in -T..T, ‖mrtDyadicPolynomial b N t‖ ^ 2) ≤ _ at hbound
  apply hbound.trans
  calc
    _ ≤ 8 * Real.exp 1 * (T + ((2 * N : ℕ) : ℝ)) * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * Real.exp 1 * (T / (N : ℝ) + 2) := by
      push_cast
      field_simp
    _ ≤ _ := by nlinarith [div_nonneg hT.le hNr.le, Real.exp_pos 1]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTSmoothEuler.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex
open scoped Classical ComplexConjugate

lemma mrt_line_one_euler_term (F : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    LSeries.term F (1 + (t : ℂ) * Complex.I) n = mrtPrimeEulerTerm F t n := by
  have he : conj (mrtArchimedeanTwist t n) =
      Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I) := by
    rw [mrtArchimedeanTwist, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [mrt_line_one_term F hn t, mrtPrimeEulerTerm, he]
  ring

lemma mrt_LSeries_term_pow (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    LSeries.term F s (p ^ k) = (LSeries.term F s p) ^ k := by
  induction k with
  | zero => simp [LSeries.term, hF1]
  | succ k ih =>
    calc
      _ = LSeries.term F s (p ^ k * p) := by rw [pow_succ]
      _ = LSeries.term F s (p ^ k) * LSeries.term F s p :=
        mrt_LSeries_term_mul F hF s (pow_pos hp k) hp
      _ = _ := by rw [ih, pow_succ]

lemma mrt_LSeries_term_coprime_mul (F : ℕ → ℂ)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (s : ℂ) {m n : ℕ} (_h : m.Coprime n) :
    LSeries.term F s (m * n) = LSeries.term F s m * LSeries.term F s n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  exact mrt_LSeries_term_mul F hF s (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)

lemma mrt_prime_euler_norm_lt_one (F : ℕ → ℂ) (hF : OneBounded F)
    (t : ℝ) {p : ℕ} (hp : p.Prime) : ‖mrtPrimeEulerTerm F t p‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ (1 : ℝ) / p := mrtPrimeEulerTerm_norm_le F t hp.pos (hF p hp.pos)
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    _ < 1 := by norm_num


theorem mrt_smooth_euler_product (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) :
    Summable (fun n : Nat.smoothNumbers (N + 1) =>
      ‖LSeries.term F (1 + (t : ℂ) * Complex.I) n‖) ∧
    HasSum (fun n : Nat.smoothNumbers (N + 1) =>
      LSeries.term F (1 + (t : ℂ) * Complex.I) n)
      (∏ p ∈ primesUpTo N, (1 - mrtPrimeEulerTerm F t p)⁻¹) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have h1 : LSeries.term F s 1 = 1 := by simp [LSeries.term, hF1]
  have hlocal (p : ℕ) (hp : p.Prime) (k : ℕ) :
      LSeries.term F s (p ^ k) = (mrtPrimeEulerTerm F t p) ^ k := by
    rw [mrt_LSeries_term_pow F hF1 hF s hp.pos k,
      mrt_line_one_euler_term F hp.ne_zero t]
  have hnorm : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖LSeries.term F s (p ^ k)‖) := by
    intro p hp
    simpa only [hlocal p hp, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _)
        (mrt_prime_euler_norm_lt_one F hFb t hp))
  obtain ⟨hs, he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 (fun {_ _} h => mrt_LSeries_term_coprime_mul F hF s h) hnorm (N + 1)
  have hprod : (∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, LSeries.term F s (p ^ k)) =
      ∏ p ∈ primesUpTo N, (1 - mrtPrimeEulerTerm F t p)⁻¹ := by
    change (∏ p ∈ primesUpTo N, ∑' k : ℕ, LSeries.term F s (p ^ k)) = _
    apply prod_congr rfl
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    calc
      _ = ∑' k : ℕ, (mrtPrimeEulerTerm F t p) ^ k := tsum_congr (hlocal p hprime)
      _ = _ := (hasSum_geometric_of_norm_lt_one
        (mrt_prime_euler_norm_lt_one F hFb t hprime)).tsum_eq
  rw [hprod] at he
  exact ⟨hs, he⟩


theorem mrt_smooth_euler_distance_bound (F : ℕ → ℂ) (hF1 : F 1 = 1)
    (hF : ∀ m n, 0 < m → 0 < n → F (m * n) = F m * F n)
    (hFb : OneBounded F) (N : ℕ) (t : ℝ) :
    ‖∑' n : Nat.smoothNumbers (N + 1), LSeries.term F (1 + (t : ℂ) * Complex.I) n‖ ≤
      Real.exp ((∑ p ∈ primesUpTo N, (1 : ℝ) / p) -
        squaredDistance F (mrtArchimedeanTwist t) N +
        ∑ p ∈ primesUpTo N, (1 : ℝ) / (p : ℝ) ^ 2) := by
  rw [(mrt_smooth_euler_product F hF1 hF hFb N t).2.tsum_eq]
  exact mrt_finite_euler_distance_bound F hFb t N

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszSmoothSeries.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex MeasureTheory Erdos970
open scoped Classical

noncomputable def halaszSmoothFunction (f : ℕ → ℂ) (N n : ℕ) : ℂ :=
  if n ∈ Nat.smoothNumbers (N + 1) then f n else 0

noncomputable def halaszFiniteCoefficient (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ P then a n else 0

lemma halasz_smooth_term (f : ℕ → ℂ) (N : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (halaszSmoothFunction f N) s n =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) n := by
  by_cases hn : n ∈ Nat.smoothNumbers (N + 1) <;>
    simp [LSeries.term, halaszSmoothFunction, hn]

lemma halasz_smooth_LSeries (f : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    LSeries (halaszSmoothFunction f N) s =
      ∑' n : Nat.smoothNumbers (N + 1), LSeries.term f s n := by
  rw [LSeries, tsum_subtype (Nat.smoothNumbers (N + 1)) (LSeries.term f s)]
  exact tsum_congr (halasz_smooth_term f N s)

lemma halasz_smooth_LSeries_summable (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hbound : OneBounded f) (N : ℕ) (t : ℝ) :
    LSeriesSummable (halaszSmoothFunction f N) (1 + (t : ℂ) * Complex.I) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs : Summable (fun n : Nat.smoothNumbers (N + 1) => LSeries.term f s n) :=
    (mrt_smooth_euler_product f hf1 hf hbound N t).1.of_norm
  have hi : Summable ((Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s)) :=
    (summable_subtype_iff_indicator (s := Nat.smoothNumbers (N + 1))).mp hs
  change Summable (LSeries.term (halaszSmoothFunction f N) s)
  have he : LSeries.term (halaszSmoothFunction f N) s =
      (Nat.smoothNumbers (N + 1)).indicator (LSeries.term f s) :=
    funext (halasz_smooth_term f N s)
  rw [he]
  exact hi

lemma halasz_smooth_function_eq {f : ℕ → ℂ} {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    halaszSmoothFunction f N n = f n := by
  exact ite_eq_left (Nat.mem_smoothNumbers_of_lt hn (Nat.lt_succ_of_le hnN))

lemma halasz_finite_term (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (halaszFiniteCoefficient P a) s n =
      if n ∈ P then LSeries.term a s n else 0 := by
  by_cases hn : n ∈ P <;> simp [halaszFiniteCoefficient, LSeries.term, hn]

lemma halasz_finite_LSeries_summable (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (halaszFiniteCoefficient P a) s := by
  apply summable_of_ne_finset_zero (s := P)
  intro n hn
  simp only [halasz_finite_term, hn, ite_false]

lemma halasz_finite_LSeries (P : Finset ℕ) (a : ℕ → ℂ) (s : ℂ) :
    LSeries (halaszFiniteCoefficient P a) s = ∑ n ∈ P, LSeries.term a s n := by
  unfold LSeries
  rw [tsum_eq_sum (s := P) (fun n hn => by simp [halasz_finite_term, hn])]
  exact sum_congr rfl (fun n hn => by simp [halasz_finite_term, hn])


theorem halasz_smooth_triple_perron (f : ℕ → ℂ) (hf1 : f 1 = 1)
    (hf : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hbound : OneBounded f) (N : ℕ) (P Q : Finset ℕ) (a b : ℕ → ℂ)
    {x : ℝ} (hx : 0 < x) (hxnat : ∀ n : ℕ, x ≠ (n : ℝ)) :
    (∑ n ∈ Icc 1 ⌊x⌋₊,
      (LSeries.convolution (halaszFiniteCoefficient P a)
        (LSeries.convolution (halaszFiniteCoefficient Q b) (halaszSmoothFunction f N))) n *
          ((1 - (n : ℝ) / x : ℝ) : ℂ)) =
      VerticalIntegral' (fun s =>
        (∑ p ∈ P, LSeries.term a s p) * (∑ q ∈ Q, LSeries.term b s q) *
          LSeries (halaszSmoothFunction f N) s * modFivePerronKernel x s) 1 := by
  have hc (t : ℝ) :=
    (halasz_finite_LSeries_summable P a (1 + (t : ℂ) * Complex.I)).convolution
      ((halasz_finite_LSeries_summable Q b (1 + (t : ℂ) * Complex.I)).convolution
        (halasz_smooth_LSeries_summable f hf1 hf hbound N t))
  have hc0 := hc 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hc0
  rw [← modFivePerron_finite_sum _ (x := x) (σ := 1) hx (by norm_num) hc0 hxnat]
  simp only [VerticalIntegral', VerticalIntegral]
  congr 2
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [Complex.ofReal_one]
  rw [LSeries_convolution' (halasz_finite_LSeries_summable P a _)
    ((halasz_finite_LSeries_summable Q b _).convolution
      (halasz_smooth_LSeries_summable f hf1 hf hbound N t)),
    LSeries_convolution' (halasz_finite_LSeries_summable Q b _)
      (halasz_smooth_LSeries_summable f hf1 hf hbound N t),
    halasz_finite_LSeries, halasz_finite_LSeries]
  ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszUnsmoothing.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex

noncomputable def halaszTriangularSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ)

lemma halasz_triangle_scale (a : ℕ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * halaszTriangularSum a x =
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ) := by
  rw [halaszTriangularSum, mul_sum]
  apply sum_congr rfl
  intro n _
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp

lemma halasz_triangle_difference (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (((x + m : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
      (x : ℂ) * halaszTriangularSum a x) =
      (m : ℂ) * (∑ n ∈ Icc 1 ⌊x⌋₊, a n) +
        ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), a n * ((x + m - (n : ℝ) : ℝ) : ℂ) := by
  rw [halasz_triangle_scale a (by positivity), halasz_triangle_scale a hx.ne',
    Nat.floor_add_natCast hx.le]
  have hsplit (f : ℕ → ℂ) :
      (∑ n ∈ Icc 1 (⌊x⌋₊ + m), f n) =
      (∑ n ∈ Icc 1 ⌊x⌋₊, f n) + ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), f n := by
    simpa only [Ico_add_one_right_eq_Icc] using
      (sum_Ico_consecutive f (by omega : 1 ≤ ⌊x⌋₊ + 1)
        (by omega : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ + m) + 1)).symm
  rw [hsplit]
  have he : (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x + m - (n : ℝ) : ℝ) : ℂ)) -
      (∑ n ∈ Icc 1 ⌊x⌋₊, a n * ((x - (n : ℝ) : ℝ) : ℂ)) =
      (m : ℂ) * ∑ n ∈ Icc 1 ⌊x⌋₊, a n := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  linear_combination he

lemma halasz_triangle_remainder (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x) (m : ℕ)
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤
      B * (m : ℝ) ^ 2 := by
  have hp (n : ℕ) (hn : n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) :
      ‖a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ ≤ B * m := by
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
    have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hnlo)
    have hny : (n : ℝ) ≤ x + m := by
      have hf := Nat.floor_le hx.le
      have hn' : (n : ℝ) ≤ (⌊x⌋₊ : ℝ) + m := by exact_mod_cast hnhi
      linarith
    have hw0 : 0 ≤ x + m - (n : ℝ) := by linarith
    have hwm : x + m - (n : ℝ) ≤ (m : ℝ) := by linarith
    have hBn := hB n (mem_Icc.mpr ⟨hnlo, hnhi⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact mul_le_mul hBn hwm hw0 ((norm_nonneg _).trans hBn)
  have hc : #(Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m)) = m := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m),
        ‖a n * ((x + m - (n : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), B * m := sum_le_sum hp
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]; ring

theorem halasz_unsmoothing_error (a : ℕ → ℂ) {x B : ℝ} (hx : 0 < x)
    (m : ℕ) (hm : 0 < m)
    (hB : ∀ n ∈ Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + m), ‖a n‖ ≤ B) :
    ‖(((x + m : ℝ) : ℂ) * halaszTriangularSum a (x + m) -
        (x : ℂ) * halaszTriangularSum a x) / (m : ℂ) -
      ∑ n ∈ Icc 1 ⌊x⌋₊, a n‖ ≤ B * m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [halasz_triangle_difference a hx m, add_div, mul_div_cancel_left₀ _ hmC,
    (add_sub_cancel_left), norm_div, Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right (halasz_triangle_remainder a hx m hB) hmR.le).trans_eq
    (by field_simp)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPerronWindowKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex

noncomputable def halaszPerronWindowKernel (x δ : ℝ) (s : ℂ) : ℂ :=
  (((1 + δ : ℝ) : ℂ) * modFivePerronKernel ((1 + δ) * x) s -
    modFivePerronKernel x s) / (δ : ℂ)

lemma halasz_exp_window_difference {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 + δ) : ℂ)) - 1‖ ≤
      δ * (3 + |t|) := by
  have hy : 0 < 1 + δ := by linarith
  have hlog0 : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hlog : Real.log (1 + δ) ≤ δ := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hy
  let z := Complex.exp (((t * Real.log (1 + δ) : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz1 : ‖z - 1‖ ≤ |t| * Real.log (1 + δ) := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Real.log (1 + δ))
    simpa only [z, mul_comm Complex.I, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog0] using h
  have he : Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) *
      (Real.log (1 + δ) : ℂ)) = (((1 + δ) ^ 2 : ℝ) : ℂ) * z := by
    rw [show ((2 : ℂ) + (t : ℂ) * Complex.I) * (Real.log (1 + δ) : ℂ) =
      ((2 * Real.log (1 + δ) : ℝ) : ℂ) +
        (((t * Real.log (1 + δ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp]
    congr 1
    exact_mod_cast (show Real.exp (2 * Real.log (1 + δ)) = (1 + δ) ^ 2 by
      simpa only [Nat.cast_ofNat, Real.exp_log hy] using Real.exp_nat_mul (Real.log (1 + δ)) 2)
  rw [he, show (((1 + δ) ^ 2 : ℝ) : ℂ) * z - 1 =
    (((1 + δ) ^ 2 - 1 : ℝ) : ℂ) * z + (z - 1) by push_cast; ring]
  calc
    _ ≤ ‖(((1 + δ) ^ 2 - 1 : ℝ) : ℂ) * z‖ + ‖z - 1‖ := norm_add_le _ _
    _ ≤ ((1 + δ) ^ 2 - 1) + |t| * Real.log (1 + δ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one,
        abs_of_nonneg (by nlinarith : 0 ≤ (1 + δ) ^ 2 - 1)]
      exact add_le_add le_rfl hz1
    _ ≤ δ * (3 + |t|) := by
      have hm := mul_le_mul_of_nonneg_left hlog (abs_nonneg t)
      nlinarith

lemma halasz_perron_window_factor {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (s : ℂ) :
    halaszPerronWindowKernel x δ s =
      (x : ℂ) ^ s * (Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1) /
        ((δ : ℂ) * s * (s + 1)) := by
  have hy : 0 < 1 + δ := by linarith
  have hyexp : ((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) ^ s =
      Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) := by
    calc
      _ = ((1 + δ : ℝ) : ℂ) ^ (s + 1) := by
        rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), Complex.cpow_one]
        ring
      _ = _ := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
        congr 1
        ring
  unfold halaszPerronWindowKernel modFivePerronKernel
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le hx.le]
  calc
    _ = (x : ℂ) ^ s *
        (((1 + δ : ℝ) : ℂ) * ((1 + δ : ℝ) : ℂ) ^ s - 1) /
          ((δ : ℂ) * s * (s + 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hyexp]

theorem halasz_perron_window_bound {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      4 * x / ‖1 + (t : ℂ) * Complex.I‖ := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs : 1 ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
  have hs1 : 2 ≤ ‖s + 1‖ := by
    have h := Complex.abs_re_le_norm (s + 1)
    norm_num [s] at h
    exact h
  have ht : |t| ≤ ‖s + 1‖ := by simpa [s] using Complex.abs_im_le_norm (s + 1)
  have hs0 : 0 < ‖s‖ := by linarith
  have hs10 : 0 < ‖s + 1‖ := by linarith
  have he : ‖Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1‖ ≤
      δ * (4 * ‖s + 1‖) := by
    have he := halasz_exp_window_difference hδ hδ1 t
    have hshape : s + 1 = (2 : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
    rw [hshape]
    apply he.trans
    have hnorm : 3 + |t| ≤ 4 * ‖s + 1‖ := by linarith
    rw [← hshape]
    exact mul_le_mul_of_nonneg_left hnorm hδ.le
  rw [halasz_perron_window_factor hx hδ, norm_div, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  change x ^ s.re * ‖Complex.exp ((s + 1) * (Real.log (1 + δ) : ℂ)) - 1‖ /
    ‖(δ : ℂ) * s * (s + 1)‖ ≤ 4 * x / ‖s‖
  have hre : s.re = 1 := by simp [s]
  rw [hre, Real.rpow_one, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hδ]
  calc
    _ ≤ x * (δ * (4 * ‖s + 1‖)) / (δ * ‖s‖ * ‖s + 1‖) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hx.le) (by positivity)
    _ = _ := by field_simp [ne_of_gt hδ, ne_of_gt hs0, ne_of_gt hs10]

theorem halasz_perron_window_tail {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℝ) :
    ‖halaszPerronWindowKernel x δ (1 + (t : ℂ) * Complex.I)‖ ≤
      20 * x / (δ * (1 + t ^ 2)) := by
  have hy : 0 < 1 + δ := by linarith
  have hk1 := modFive_perron_kernel_vertical (mul_pos hy hx) (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  have hk0 := modFive_perron_kernel_vertical hx (by norm_num : (1 / 2 : ℝ) ≤ 1) t
  simp only [Real.rpow_one] at hk1 hk0
  unfold halaszPerronWindowKernel
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply (div_le_div_of_nonneg_right (norm_sub_le _ _) hδ.le).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have htop : (1 + δ) * ‖modFivePerronKernel ((1 + δ) * x)
      (1 + (t : ℂ) * Complex.I)‖ + ‖modFivePerronKernel x (1 + (t : ℂ) * Complex.I)‖ ≤
      20 * x / (1 + t ^ 2) := by
    calc
      _ ≤ (1 + δ) * (4 * ((1 + δ) * x) / (1 + t ^ 2)) + 4 * x / (1 + t ^ 2) :=
        (add_le_add) (mul_le_mul_of_nonneg_left hk1 hy.le) hk0
      _ ≤ _ := by
        have hδ2 : (1 + δ) ^ 2 ≤ 4 := by nlinarith
        have hnum : (1 + δ) * (4 * ((1 + δ) * x)) + 4 * x ≤ 20 * x := by
          nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hδ2)]
        calc
          _ = ((1 + δ) * (4 * ((1 + δ) * x)) + 4 * x) / (1 + t ^ 2) := by ring
          _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  exact (div_le_div_of_nonneg_right htop hδ.le).trans_eq (by
    field_simp [ne_of_gt hδ, show (1 + t ^ 2 : ℝ) ≠ 0 by positivity])

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszWindowIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Complex MeasureTheory Finset

lemma halasz_vertical_norm (t : ℝ) :
    ‖(1 : ℂ) + (t : ℂ) * I‖ = Real.sqrt (1 + t ^ 2) := by
  rw [Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, pow_two]

lemma halasz_window_middle_bound {x δ T A : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (P Q F : ℝ → ℂ) (hP : Continuous P) (hQ : Continuous Q)
    (hF : ∀ t ∈ Set.Icc (-T) T, ‖F t‖ ≤ A) :
    ‖∫ t in -T..T, P t * Q t * F t *
      halaszPerronWindowKernel x δ (1 + (t : ℂ) * I)‖ ≤
      (4 * x * A) * (Real.sqrt (∫ t in -T..T, ‖P t‖ ^ 2) *
        Real.sqrt (∫ t in -T..T, ‖Q t‖ ^ 2 * (1 + t ^ 2)⁻¹)) := by
  let G := fun t : ℝ => ‖P t‖ * ‖Q t‖ / Real.sqrt (1 + t ^ 2)
  have hG : Continuous G := by
    exact (hP.norm.mul hQ.norm).div ((continuous_const.add (continuous_id.pow 2)).sqrt)
      (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      ‖P t * Q t * F t * halaszPerronWindowKernel x δ (1 + (t : ℂ) * I)‖ ≤
        (4 * x * A) * G t := by
    rw [norm_mul, norm_mul, norm_mul]
    have hk := halasz_perron_window_bound hx hδ hδ1 t
    rw [halasz_vertical_norm] at hk
    calc
      _ ≤ (‖P t‖ * ‖Q t‖ * A) * (4 * x / Real.sqrt (1 + t ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hF t ht) (by positivity)) hk
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [G]; ring
  calc
    _ ≤ ∫ t in -T..T, (4 * x * A) * G t := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Filter.Eventually.of_forall (fun t ht => hbound t ⟨ht.1.le, ht.2⟩))
        ((hG.const_mul _).intervalIntegrable _ _)
    _ = (4 * x * A) * ∫ t in -T..T, G t := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (halasz_weighted_integral_cauchy_schwarz (by linarith) P Q hP hQ) (by positivity)

theorem halasz_prime_window_middle : ∃ C B : ℝ, 0 < C ∧ 2 ≤ B ∧
    ∀ (x δ T A : ℝ), 0 < x → 0 < δ → δ ≤ 1 → B ≤ T → 0 ≤ A →
    ∀ (P Q : Finset ℕ), (∀ p ∈ P, p.Prime ∧ T ^ 2 ≤ (p : ℝ)) →
      (∀ q ∈ Q, q.Prime) → ∀ (a b : ℕ → ℂ) (F : ℝ → ℂ),
      (∀ t ∈ Set.Icc (-T) T, ‖F t‖ ≤ A) →
      ‖∫ t in -T..T,
        mrtExponentialPolynomial P (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ))
          (fun p => -Real.log (p : ℝ)) t *
        mrtExponentialPolynomial Q (fun q => b q * ((Real.log (q : ℝ) / q : ℝ) : ℂ))
          (fun q => -Real.log (q : ℝ)) t * F t *
        halaszPerronWindowKernel x δ (1 + (t : ℂ) * I)‖ ≤
        (C * x * A) * (Real.sqrt (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) := by
  obtain ⟨C₁, B, hC₁, hB, hfirst⟩ := halasz_prime_mean_square
  obtain ⟨C₂, hC₂, hsecond⟩ := halasz_prime_mean_square_cauchy
  refine ⟨4 * Real.sqrt C₁ * Real.sqrt C₂, B, by positivity, hB, ?_⟩
  intro x δ T A hx hδ hδ1 hBT hA P Q hP hQ a b F hF
  have hT : 0 ≤ T := (by linarith : (0 : ℝ) ≤ B).trans hBT
  let P₁ := mrtExponentialPolynomial P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ))
  let Q₁ := mrtExponentialPolynomial Q
    (fun q => b q * ((Real.log (q : ℝ) / q : ℝ) : ℂ)) (fun q => -Real.log (q : ℝ))
  have hp : (∫ t in -T..T, ‖P₁ t‖ ^ 2) ≤
      C₁ * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p) := hfirst T P hBT hP a
  have hqi := halasz_cauchy_polynomial_integrable Q
    (fun q => b q * ((Real.log (q : ℝ) / q : ℝ) : ℂ)) (fun q => -Real.log (q : ℝ))
  have hq : (∫ t in -T..T, ‖Q₁ t‖ ^ 2 * (1 + t ^ 2)⁻¹) ≤
      C₂ * ∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact (setIntegral_le_integral hqi (Filter.Eventually.of_forall (fun t => by positivity))).trans
      (hsecond Q hQ b)
  have hmid := halasz_window_middle_bound hx hδ hδ1 hT hA P₁ Q₁ F
    (halasz_polynomial_continuous P _ _) (halasz_polynomial_continuous Q _ _) hF
  apply hmid.trans
  calc
    _ ≤ (4 * x * A) *
        (Real.sqrt (C₁ * ∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) *
          Real.sqrt (C₂ * ∑ q ∈ Q, ‖b q‖ ^ 2 * (Real.log (q : ℝ) / q))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by rw [Real.sqrt_mul hC₁.le, Real.sqrt_mul hC₂.le]; ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPrimePolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Complex
open scoped Classical

noncomputable def halaszPrimePolynomial (P : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  mrtExponentialPolynomial P
    (fun p => a p * ((Real.log (p : ℝ) / p : ℝ) : ℂ)) (fun p => -Real.log (p : ℝ)) t

lemma halasz_prime_polynomial_series (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    (∑ p ∈ P, LSeries.term (fun p => (Real.log (p : ℝ) : ℂ) * a p)
      (1 + (t : ℂ) * I) p) = halaszPrimePolynomial P a t := by
  unfold halaszPrimePolynomial mrtExponentialPolynomial
  apply sum_congr rfl
  intro p hp
  rw [mrt_line_one_term _ (hP p hp).ne_zero t]
  push_cast
  ring

lemma halasz_prime_polynomial_continuous (P : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (halaszPrimePolynomial P a) := halasz_polynomial_continuous P _ _

lemma halasz_prime_polynomial_norm (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) (t : ℝ) :
    ‖halaszPrimePolynomial P a t‖ ≤ ∑ p ∈ P, ‖a p‖ * (Real.log (p : ℝ) / p) := by
  apply (halasz_polynomial_norm_le P _ _ t).trans_eq
  apply sum_congr rfl
  intro p hp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _)

lemma halasz_prime_polynomial_bounded (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (ha : ∀ p ∈ P, ‖a p‖ ≤ R) (t : ℝ) :
    ‖halaszPrimePolynomial P a t‖ ≤ R * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  apply (halasz_prime_polynomial_norm P a hP t).trans
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (ha p hp)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _))

lemma halasz_prime_coefficient_square_mass (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (ha : ∀ p ∈ P, ‖a p‖ ≤ R) :
    (∑ p ∈ P, ‖a p‖ ^ 2 * (Real.log (p : ℝ) / p)) ≤
      R ^ 2 * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha p hp) 2)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)) (Nat.cast_nonneg _))

lemma halasz_adaptive_coefficient_bound (f : ℕ → ℂ) (hf : OneBounded f)
    {X v : ℝ} (hv : 0 < v) {p : ℕ} (hp : 0 < p)
    (hlog : v ≤ Real.log (X / p)) :
    ‖f p / (Real.log (X / p) : ℂ)‖ ≤ v⁻¹ := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hv.trans_le hlog)]
  exact (div_le_div_of_nonneg_right (hf p hp) (hv.le.trans hlog)).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le hv hlog)

lemma halasz_finite_prime_mangoldt_bound (P : Finset ℕ) (a : ℕ → ℂ)
    (hP : ∀ p ∈ P, p.Prime) {R : ℝ} (hR : 0 ≤ R) (ha : ∀ p ∈ P, ‖a p‖ ≤ R) (n : ℕ) :
    ‖halaszFiniteCoefficient P (fun p => (Real.log (p : ℝ) : ℂ) * a p) n‖ ≤
      R * ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n ∈ P
  · rw [halaszFiniteCoefficient, ite_eq_left hn, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (hP n hn).one_le)),
      ArithmeticFunction.vonMangoldt_apply_prime (hP n hn)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (ha n hn)
      (Real.log_nonneg (by exact_mod_cast (hP n hn).one_le))
  · rw [halaszFiniteCoefficient, ite_eq_right hn, norm_zero]
    exact mul_nonneg hR ArithmeticFunction.vonMangoldt_nonneg

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPrimeTruncation.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimeTerm (f : ℕ → ℂ) (N p : ℕ) : ℂ :=
  (Real.log (p : ℝ) : ℂ) * f p * (∑ m ∈ Icc 1 (N / p), f m)

noncomputable def halaszPrimePrefix (f : ℕ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ sievePrimesUpTo x, halaszPrimeTerm f N p

noncomputable def halaszPrimeBandConvolution (f : ℕ → ℂ) (N : ℕ) (L U : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L U, halaszPrimeTerm f N p

lemma halasz_prime_term_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N p : ℕ) (hp : p.Prime) :
    ‖halaszPrimeTerm f N p‖ ≤ (N : ℝ) * (Real.log (p : ℝ) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := by
    apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  unfold halaszPrimeTerm
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p : ℝ) * 1 * ((N / p : ℕ) : ℝ) := by
      gcongr
      · exact hf p hp.pos
      · exact halasz_bounded_prefix_norm f hf (N / p)
    _ ≤ Real.log (p : ℝ) * ((N : ℝ) / p) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiv hlog
    _ = _ := by ring

lemma halasz_prime_set_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ‖∑ p ∈ P, halaszPrimeTerm f N p‖ ≤
      (N : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / p := by
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  exact sum_le_sum (fun p hp => halasz_prime_term_bound f hf N p (hP p hp))

lemma halasz_prime_prefix_eq (f : ℕ → ℂ) (N : ℕ) :
    halaszPrimePrefix f N N = halaszPrimeConvolution f N := by
  have he : sievePrimesUpTo (N : ℝ) = (Icc 1 N).filter Nat.Prime := by
    ext p
    simp only [sievePrimesUpTo, Nat.floor_natCast, mem_filter, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  simp only [halaszPrimePrefix, he, halaszPrimeConvolution, halaszPrimeTerm]

lemma halasz_prime_band_eq (f : ℕ → ℂ) (N : ℕ) {L U : ℝ} (hLU : L ≤ U) :
    halaszPrimeBandConvolution f N L U =
      halaszPrimePrefix f N U - halaszPrimePrefix f N L := by
  exact sum_sdiff_eq_sub (f := halaszPrimeTerm f N) (mrt_sievePrimesUpTo_mono hLU)

lemma halasz_prime_prefix_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖halaszPrimePrefix f N x‖ ≤ (N : ℝ) * (Real.log x + halaszMertensConstant) := by
  exact (halasz_prime_set_bound f hf N _ (sievePrimesUpTo_prime x)).trans
    (mul_le_mul_of_nonneg_left (halasz_prime_prefix_mass_le hx) (Nat.cast_nonneg _))

lemma halasz_prime_band_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {L U : ℝ} (hL : 1 ≤ L) (hLU : L ≤ U) :
    ‖halaszPrimeBandConvolution f N L U‖ ≤
      (N : ℝ) * (Real.log U - Real.log L + 2 * halaszMertensConstant) := by
  exact (halasz_prime_set_bound f hf N _ (fun _ hp => mrtPrimeBand_prime hp)).trans
    (mul_le_mul_of_nonneg_left (halasz_prime_band_mass_le hL hLU) (Nat.cast_nonneg _))

theorem halasz_prime_truncation_error (f : ℕ → ℂ) (hf : OneBounded f)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    ‖halaszPrimeConvolution f N - halaszPrimeBandConvolution f N L ((N : ℝ) / 2)‖ ≤
      (N : ℝ) * (Real.log L + Real.log 2 + 3 * halaszMertensConstant) := by
  have hN : (2 : ℝ) ≤ N := by linarith
  have hhalf : (N : ℝ) / 2 ≤ N := by linarith
  have he : halaszPrimeConvolution f N -
      halaszPrimeBandConvolution f N L ((N : ℝ) / 2) =
      halaszPrimePrefix f N L +
        halaszPrimeBandConvolution f N ((N : ℝ) / 2) N := by
    rw [halasz_prime_band_eq f N hLN, halasz_prime_band_eq f N hhalf,
      halasz_prime_prefix_eq]
    ring
  rw [he]
  calc
    _ ≤ ‖halaszPrimePrefix f N L‖ +
        ‖halaszPrimeBandConvolution f N ((N : ℝ) / 2) N‖ := norm_add_le _ _
    _ ≤ (N : ℝ) * (Real.log L + halaszMertensConstant) +
        (N : ℝ) * (Real.log 2 + 2 * halaszMertensConstant) := by
      apply add_le_add (halasz_prime_prefix_bound f hf N hL)
      exact (halasz_prime_set_bound f hf N _ (fun _ hp => mrtPrimeBand_prime hp)).trans
        (mul_le_mul_of_nonneg_left (halasz_upper_half_prime_mass hN) (Nat.cast_nonneg _))
    _ = _ := by ring

theorem halasz_truncated_convolution_mean_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) (hLN : L ≤ (N : ℝ) / 2) :
    Real.log (N : ℝ) * ‖∑ n ∈ Icc 1 N, f n‖ ≤
      ‖halaszPrimeBandConvolution f N L ((N : ℝ) / 2)‖ +
        (N : ℝ) * (Real.log L + Real.log 2 + 3 * halaszMertensConstant +
          halaszPrimePowerConstant + 1) := by
  have hN : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have ht := halasz_prime_truncation_error f hf N hL hLN
  have hm := halasz_prime_convolution_mean_bound f hf hmul N hN
  have hn := norm_add_le (halaszPrimeBandConvolution f N L ((N : ℝ) / 2))
    (halaszPrimeConvolution f N - halaszPrimeBandConvolution f N L ((N : ℝ) / 2))
  rw [add_sub_cancel] at hn
  linarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszDoubleConvolution.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszDoubleConvolution (f : ℕ → ℂ) (N : ℕ) (L : ℝ) : ℂ :=
  ∑ p ∈ mrtPrimeBand L ((N : ℝ) / 2),
    (Real.log (p : ℝ) : ℂ) * f p *
      (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ))

lemma halasz_divisor_cutoff {N p : ℕ} (hp : 0 < p) (hpN : 2 * p ≤ N) :
    1 ≤ N / p ∧ ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p ∧
      (N : ℝ) / p ≤ 2 * ((N / p : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hM : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  refine ⟨hM, ?_, ?_⟩
  · apply (le_div_iff₀ hp0).mpr
    exact_mod_cast Nat.div_mul_le_self N p
  · have hmod : ((N % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt N hp
    have hid : ((N % p : ℕ) : ℝ) + (p : ℝ) * ((N / p : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.mod_add_div N p
    have hM1 : (1 : ℝ) ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hM
    apply (div_le_iff₀ hp0).mpr
    nlinarith

theorem halasz_double_convolution_error (f : ℕ → ℂ) (hf : OneBounded f)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n)
    (N : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    ‖halaszPrimeBandConvolution f N L ((N : ℝ) / 2) -
        halaszDoubleConvolution f N L‖ ≤
      halaszInnerErrorConstant * (N : ℝ) *
        ∑ p ∈ mrtPrimeBand L ((N : ℝ) / 2),
          Real.log (p : ℝ) / ((p : ℝ) * Real.log ((N : ℝ) / p)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by linarith
  unfold halaszPrimeBandConvolution halaszDoubleConvolution halaszPrimeTerm
  rw [← sum_sub_distrib, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have hprime := mrtPrimeBand_prime hp
  have hb := mrtPrimeBand_bounds hL0 (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2) hp
  have hpN : 2 * p ≤ N := by exact_mod_cast (show 2 * (p : ℝ) ≤ N by linarith)
  obtain ⟨hM, hMx, hxM⟩ := halasz_divisor_cutoff hprime.pos hpN
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hx : 1 < (N : ℝ) / p := by
    have hh : (2 : ℝ) ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by linarith)
    linarith
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog]
  calc
    _ ≤ Real.log (p : ℝ) * 1 *
        (halaszInnerErrorConstant * ((N : ℝ) / p) / Real.log ((N : ℝ) / p)) := by
      gcongr
      · exact hf p hprime.pos
      · exact halasz_real_inner_approximation f hf hmul (N / p) hM hx hMx hxM
    _ = _ := by ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszTriplePrefix.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_convolution_prefix (a b : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (LSeries.convolution a b) n) =
      ∑ p ∈ Icc 1 N, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  simp_rw [LSeries.convolution_def]
  rw [halasz_sum_divisorsAntidiagonal (fun p m => a p * b m) N,
    halasz_hyperbola_rows (fun p m => a p * b m) N]
  exact sum_congr rfl (fun p _ => (mul_sum _ _ _).symm)

lemma halasz_finite_convolution_prefix (P : Finset ℕ) (a b : ℕ → ℂ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) :
    (∑ n ∈ Icc 1 N, (LSeries.convolution (halaszFiniteCoefficient P a) b) n) =
      ∑ p ∈ P, a p * ∑ m ∈ Icc 1 (N / p), b m := by
  rw [halasz_convolution_prefix]
  rw [← sum_subset hP (fun p _ hp => by simp [halaszFiniteCoefficient, hp])]
  apply sum_congr rfl
  intro p hp
  simp [halaszFiniteCoefficient, hp]

lemma halasz_prime_smooth_prefix (f : ℕ → ℂ) (N M : ℕ) (hMN : M ≤ N)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ q, q.Prime → q ≤ M → q ∈ Q) :
    (∑ n ∈ Icc 1 M,
      (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * f q)) (halaszSmoothFunction f N)) n) = halaszPrimeConvolution f M := by
  rw [halasz_convolution_prefix, halaszPrimeConvolution, sum_filter]
  apply sum_congr rfl
  intro p hp
  have hpM := (mem_Icc.mp hp).2
  have hs : (∑ m ∈ Icc 1 (M / p), halaszSmoothFunction f N m) =
      ∑ m ∈ Icc 1 (M / p), f m := by
    apply sum_congr rfl
    intro m hm
    exact halasz_smooth_function_eq (mem_Icc.mp hm).1
      (((mem_Icc.mp hm).2.trans (Nat.div_le_self M p)).trans hMN)
  rw [hs]
  by_cases hprime : p.Prime
  · simp [halaszFiniteCoefficient, hcover p hprime hpM, hprime]
  · have hpQ : p ∉ Q := fun h => hprime (hQ p h)
    simp [halaszFiniteCoefficient, hpQ, hprime]

theorem halasz_grouped_triple_prefix (f : ℕ → ℂ) (N : ℕ) (P Q : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hQ : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ p ∈ P, ∀ q, q.Prime → q ≤ N / p → q ∈ Q) :
    (∑ n ∈ Icc 1 N,
      (LSeries.convolution (halaszFiniteCoefficient P
          (fun p => (Real.log (p : ℝ) : ℂ) * f p / (Real.log ((N : ℝ) / p) : ℂ)))
        (LSeries.convolution (halaszFiniteCoefficient Q (fun q => (Real.log (q : ℝ) : ℂ) * f q)) (halaszSmoothFunction f N))) n) =
      ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * f p *
        (halaszPrimeConvolution f (N / p) / (Real.log ((N : ℝ) / p) : ℂ)) := by
  rw [halasz_finite_convolution_prefix P _ _ N hP]
  apply sum_congr rfl
  intro p hp
  rw [halasz_prime_smooth_prefix f N (N / p) (Nat.div_le_self N p) Q hQ (hcover p hp)]
  ring

lemma halasz_smooth_oneBounded (f : ℕ → ℂ) (hf : OneBounded f) (N : ℕ) :
    OneBounded (halaszSmoothFunction f N) := by
  intro n hn
  unfold halaszSmoothFunction
  split_ifs
  · exact hf n hn
  · simp

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszCoefficientBound.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

lemma halasz_mangoldt_convolution_bound (a f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, ‖a n‖ ≤ c * ArithmeticFunction.vonMangoldt n) (hf : OneBounded f) (n : ℕ) :
    ‖(LSeries.convolution a f) n‖ ≤ c * Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [LSeries.convolution_def]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, c * ArithmeticFunction.vonMangoldt p.1 := by
      apply sum_le_sum
      intro p hp
      have hp0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2
      rw [norm_mul]
      exact (mul_le_mul (ha p.1) (hf p.2 (Nat.pos_of_ne_zero hp0)) (norm_nonneg _)
        (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg)).trans_eq (mul_one _)
    _ = c * Real.log (n : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => c * ArithmeticFunction.vonMangoldt a),
        ← mul_sum, ArithmeticFunction.vonMangoldt_sum]

lemma halasz_triple_coefficient_bound (a b f : ℕ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ n, ‖a n‖ ≤ c * ArithmeticFunction.vonMangoldt n)
    (hb : ∀ n, ‖b n‖ ≤ ArithmeticFunction.vonMangoldt n) (hf : OneBounded f) (n : ℕ) :
    ‖(LSeries.convolution a (LSeries.convolution b f)) n‖ ≤ c * (Real.log (n : ℝ)) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnpos)
  have hinner (m : ℕ) : ‖(LSeries.convolution b f) m‖ ≤ Real.log (m : ℝ) := by
    simpa only [one_mul] using halasz_mangoldt_convolution_bound b f (c := 1)
      (by norm_num) (fun n => by simpa using hb n) hf m
  rw [LSeries.convolution_def]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
        c * ArithmeticFunction.vonMangoldt p.1 * Real.log (n : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hpmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hp0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      have hp2pos := Nat.pos_of_ne_zero hp0.2
      have hp2le : p.2 ≤ n := by
        rw [← hpmul]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp0.1)
      have hlog : Real.log (p.2 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp2pos) (by exact_mod_cast hp2le)
      rw [norm_mul]
      exact (mul_le_mul (ha p.1) (hinner p.2) (norm_nonneg _)
        (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg)).trans
        (mul_le_mul_of_nonneg_left hlog (mul_nonneg hc ArithmeticFunction.vonMangoldt_nonneg))
    _ = c * Real.log (n : ℝ) ^ 2 := by
      rw [Nat.sum_divisorsAntidiagonal
        (fun a _ => c * ArithmeticFunction.vonMangoldt a * Real.log (n : ℝ)),
        ← sum_mul, ← mul_sum, ArithmeticFunction.vonMangoldt_sum]
      ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszLogBands.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_mem_prime_band {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℕ} (hp : p.Prime) (hap : a < p) (hpb : (p : ℝ) ≤ b) :
    p ∈ mrtPrimeBand a b := by
  apply mem_sdiff.mpr
  constructor
  · exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hb).mpr hpb), hp⟩
  · intro h
    have hpa := (Nat.le_floor_iff ha).mp (mem_Iic.mp (mem_filter.mp h).1)
    linarith

lemma halasz_log_band_endpoints {X v : ℝ} (hX : 0 < X)
    {p : ℕ} (hp : p.Prime)
    (hlo : v ≤ Real.log (X / p)) (hhi : Real.log (X / p) < 2 * v) :
    X / Real.exp (2 * v) < p ∧ (p : ℝ) ≤ X / Real.exp v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hxquot : 0 < X / p := div_pos hX hp0
  have hexlo : Real.exp v ≤ X / p := (Real.le_log_iff_exp_le hxquot).mp hlo
  have hexhi : X / p < Real.exp (2 * v) := (Real.log_lt_iff_lt_exp hxquot).mp hhi
  constructor
  · apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have h := (div_lt_iff₀ hp0).mp hexhi
    nlinarith
  · apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have h := (le_div_iff₀ hp0).mp hexlo
    nlinarith

theorem halasz_log_band_mass {X v : ℝ} (hX : 0 < X) (hv : 0 < v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ v + 2 * halaszMertensConstant := by
  let a := max 1 (X / Real.exp (2 * v))
  let b := X / Real.exp v
  have hb0 : 0 < b := div_pos hX (Real.exp_pos _)
  by_cases hb : 1 ≤ b
  · have hlower : X / Real.exp (2 * v) ≤ b :=
      div_le_div_of_nonneg_left hX.le (Real.exp_pos _)
        (Real.exp_le_exp.mpr (by linarith))
    have ha : 1 ≤ a := le_max_left _ _
    have hab : a ≤ b := max_le hb hlower
    have hsub : P ⊆ mrtPrimeBand a b := by
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      obtain ⟨hpa, hpb⟩ := halasz_log_band_endpoints hX hprime hlo hhi
      exact halasz_mem_prime_band (by dsimp [a]; positivity) hb0.le hprime
        (max_lt (by exact_mod_cast hprime.one_lt) hpa) hpb
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ) / p)
      hsub (fun p hp _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (mrtPrimeBand_prime hp).one_le))
        (Nat.cast_nonneg _))
    have hlog : Real.log b - Real.log a ≤ v := by
      have hloga : Real.log (X / Real.exp (2 * v)) ≤ Real.log a :=
        Real.log_le_log (div_pos hX (Real.exp_pos _)) (le_max_right _ _)
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp] at hloga
      dsimp [b]
      rw [Real.log_div hX.ne' (Real.exp_ne_zero _), Real.log_exp]
      linarith
    exact hsum.trans ((halasz_prime_band_mass_le ha hab).trans (by linarith))
  · have hempty : P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hprime, hlo, hhi⟩ := hP p hp
      have hpb := (halasz_log_band_endpoints hX hprime hlo hhi).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      linarith
    rw [hempty, sum_empty]
    exact add_nonneg hv.le (mul_nonneg (by norm_num) halaszMertensConstant_nonneg)

theorem halasz_log_band_mass_linear {X v : ℝ} (hX : 0 < X) (hv : Real.log 2 ≤ v)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧
      v ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * v) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤
      (1 + 2 * halaszMertensConstant / Real.log 2) * v := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (halasz_log_band_mass hX (htwo.trans_le hv) P hP).trans
  have hm := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 2 * halaszMertensConstant / Real.log 2 from
      div_nonneg (mul_nonneg (by norm_num) halaszMertensConstant_nonneg) htwo.le)
  rw [div_mul_cancel₀ _ htwo.ne'] at hm
  nlinarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszBandPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszBandIndex (y : ℝ) : ℕ := Nat.log 2 ⌊y / Real.log 2⌋₊

noncomputable def halaszBandScale (j : ℕ) : ℝ := Real.log 2 * 2 ^ j

lemma halasz_band_scale_bounds {y : ℝ} (hy : Real.log 2 ≤ y) :
    halaszBandScale (halaszBandIndex y) ≤ y ∧
      y < 2 * halaszBandScale (halaszBandIndex y) := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy0 : 0 ≤ y / Real.log 2 := div_nonneg (htwo.le.trans hy) htwo.le
  have hfloor : 1 ≤ ⌊y / Real.log 2⌋₊ :=
    (Nat.le_floor_iff hy0).mpr ((le_div_iff₀ htwo).mpr (by simpa using hy))
  have hlow := Nat.pow_log_le_self 2 (by omega : ⌊y / Real.log 2⌋₊ ≠ 0)
  have hhigh := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊y / Real.log 2⌋₊
  have hlowR : (2 : ℝ) ^ halaszBandIndex y ≤ (⌊y / Real.log 2⌋₊ : ℝ) := by
    exact_mod_cast hlow
  have hhighR : (⌊y / Real.log 2⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (halaszBandIndex y + 1) := by
    exact_mod_cast hhigh
  constructor
  · have h := hlowR.trans (Nat.floor_le hy0)
    have hh := (le_div_iff₀ htwo).mp h
    simpa only [halaszBandScale, mul_comm] using hh
  · have h := (Nat.lt_floor_add_one (y / Real.log 2)).trans_le hhighR
    have hh := (div_lt_iff₀ htwo).mp h
    simpa only [halaszBandScale, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hh

lemma halasz_band_index_mono {y Y : ℝ} (hyY : y ≤ Y) :
    halaszBandIndex y ≤ halaszBandIndex Y := by
  apply Nat.log_mono_right
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right hyY (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

noncomputable def halaszPrimeBandPart (P : Finset ℕ) (X : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p : ℕ => halaszBandIndex (Real.log (X / p)) = j)

lemma halasz_prime_band_part_bounds (P : Finset ℕ) {X : ℝ} {j p : ℕ}
    (hP : ∀ p ∈ P, Real.log 2 ≤ Real.log (X / p))
    (hp : p ∈ halaszPrimeBandPart P X j) :
    halaszBandScale j ≤ Real.log (X / p) ∧ Real.log (X / p) < 2 * halaszBandScale j := by
  obtain ⟨hpP, hpj⟩ := mem_filter.mp hp
  simpa only [hpj] using halasz_band_scale_bounds (hP p hpP)

theorem halasz_prime_band_partition (P : Finset ℕ) {X Y : ℝ}
    (hP : ∀ p ∈ P, Real.log (X / p) ≤ Y) (a : ℕ → ℂ) :
    (∑ p ∈ P, a p) =
      ∑ j ∈ range (halaszBandIndex Y + 1), ∑ p ∈ halaszPrimeBandPart P X j, a p := by
  symm
  apply sum_fiberwise_of_maps_to
  intro p hp
  exact mem_range.mpr (Nat.lt_succ_of_le (halasz_band_index_mono (hP p hp)))

lemma halasz_band_scale_ge_log_two (j : ℕ) : Real.log 2 ≤ halaszBandScale j := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  simpa only [mul_one, halaszBandScale] using
    mul_le_mul_of_nonneg_left hp (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszBandSummation.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

lemma halasz_band_scale_sum (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) = Real.log 2 * ((2 : ℝ) ^ J - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, pow_succ]
      ring

lemma halasz_band_scale_sum_le (J : ℕ) :
    (∑ j ∈ range J, halaszBandScale j) ≤ halaszBandScale J := by
  rw [halasz_band_scale_sum]
  dsimp [halaszBandScale]
  have htwo := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  nlinarith

lemma halasz_band_inverse_sum (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) =
      (2 / Real.log 2) * (1 - ((2 : ℝ)⁻¹) ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [sum_range_succ, ih]
      simp only [halaszBandScale, mul_inv_rev, inv_pow, pow_succ]
      ring

lemma halasz_band_inverse_sum_le (J : ℕ) :
    (∑ j ∈ range J, (halaszBandScale j)⁻¹) ≤ 2 / Real.log 2 := by
  rw [halasz_band_inverse_sum]
  have htwo : 0 ≤ 2 / Real.log 2 := by positivity
  have hp : 0 ≤ ((2 : ℝ)⁻¹) ^ J := by positivity
  nlinarith

lemma halasz_band_min_split {A : ℝ} (_hA : 0 ≤ A) (J k : ℕ) (hk : k ≤ J) :
    (∑ j ∈ range J, min A (halaszBandScale j)) ≤
      halaszBandScale k + (J - k : ℕ) * A := by
  rw [← sum_range_add_sum_Ico _ hk]
  have hfirst : (∑ j ∈ range k, min A (halaszBandScale j)) ≤ halaszBandScale k :=
    (sum_le_sum (fun j _ => min_le_right _ _)).trans (halasz_band_scale_sum_le k)
  have hlast : (∑ j ∈ Ico k J, min A (halaszBandScale j)) ≤ (J - k : ℕ) * A := by
    apply (sum_le_sum (fun j _ => min_le_left _ _)).trans_eq
    simp
  exact add_le_add hfirst hlast

theorem halasz_band_saving_sum : ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ) (V M : ℝ), 0 ≤ V → 0 ≤ M → halaszBandScale J ≤ 2 * V →
      (∑ j ∈ range J, min (V * Real.exp (-M)) (halaszBandScale j)) ≤
        C * V * (M + 1) * Real.exp (-M) := by
  let C := 1 / Real.log 2 + 3
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J V M hV hM htop
  let r : ℕ := ⌈M / Real.log 2⌉₊
  let A := V * Real.exp (-M)
  have hA : 0 ≤ A := mul_nonneg hV (Real.exp_pos _).le
  have hrlo : M / Real.log 2 ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < M / Real.log 2 + 1 := Nat.ceil_lt_add_one (div_nonneg hM htwo.le)
  have hpow : Real.exp M ≤ (2 : ℝ) ^ r := by
    have h := Real.exp_le_exp.mpr ((div_le_iff₀ htwo).mp hrlo)
    simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  have hsum : (∑ j ∈ range J, min A (halaszBandScale j)) ≤ ((r : ℝ) + 2) * A := by
    by_cases hrJ : r ≤ J
    · have hscale : halaszBandScale (J - r) ≤ 2 * A := by
        have hmul : halaszBandScale (J - r) * (2 : ℝ) ^ r = halaszBandScale J := by
          dsimp [halaszBandScale]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hrJ]
        calc
          _ = halaszBandScale J / (2 : ℝ) ^ r := by rw [← hmul]; field_simp
          _ ≤ 2 * V / (2 : ℝ) ^ r := div_le_div_of_nonneg_right htop (by positivity)
          _ ≤ 2 * V / Real.exp M := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hpow
          _ = 2 * A := by dsimp [A]; rw [Real.exp_neg]; ring
      have hs := halasz_band_min_split hA J (J - r) (Nat.sub_le _ _)
      have hcard : J - (J - r) = r := Nat.sub_sub_self hrJ
      rw [hcard] at hs
      nlinarith
    · have hcount : (J : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hrJ))
      have hs : (∑ j ∈ range J, min A (halaszBandScale j)) ≤ (J : ℝ) * A := by
        apply (sum_le_sum (fun j _ => min_le_left _ _)).trans_eq
        simp
      nlinarith
  have hlinear : (r : ℝ) + 2 ≤ C * (M + 1) := by
    have hi : 0 ≤ 1 / Real.log 2 := by positivity
    dsimp [C]
    rw [div_eq_mul_inv] at hrhi
    simp only [one_div] at hi ⊢
    nlinarith
  calc
    _ ≤ ((r : ℝ) + 2) * A := hsum
    _ ≤ (C * (M + 1)) * A := mul_le_mul_of_nonneg_right hlinear hA
    _ = _ := by dsimp [A]; ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Filter

lemma halasz_eventually_numeric_scale (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, 3 ≤ x ∧ 1 ≤ Real.log (Real.log x) ∧
      2 ≤ Real.log x ^ 4 ∧ Real.log x ^ 16 ≤ x / 2 ∧ B ≤ Real.log x ^ 8 := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 16)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 B))
  have hloglog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_ge_atTop (3 : ℝ), hlog, hloglog, hsmall] with x hx hl hll hs
  have hl2 : 2 ≤ Real.log x := (le_max_left _ _).trans hl
  have hl1 : 1 ≤ Real.log x := by linarith
  dsimp only [id] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log x) 16),
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x)] at hs
  refine ⟨hx, hll, ?_, by linarith, ?_⟩
  · exact hl2.trans (le_self_pow₀ hl1 (by norm_num : (4 : ℕ) ≠ 0))
  · exact ((le_max_right _ _).trans hl).trans (le_self_pow₀ hl1 (by norm_num : (8 : ℕ) ≠ 0))

lemma halasz_smoothing_integer {N : ℕ} (hN : 2 ≤ N)
    (hlog : 2 ≤ Real.log (N : ℝ) ^ 4) (hsmall : Real.log (N : ℝ) ^ 4 ≤ N) :
    let m := ⌈(N : ℝ) / Real.log (N : ℝ) ^ 4⌉₊
    0 < m ∧ m ≤ N ∧ (N : ℝ) / Real.log (N : ℝ) ^ 4 ≤ m ∧
      (m : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 4) ∧
      ((N : ℝ) + 1 / 2) / m ≤ 2 * Real.log (N : ℝ) ^ 4 := by
  let L := Real.log (N : ℝ) ^ 4
  let m := ⌈(N : ℝ) / L⌉₊
  have hL : 0 < L := by dsimp [L]; linarith
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hratio : 1 ≤ (N : ℝ) / L := (le_div_iff₀ hL).mpr (by simpa [L] using hsmall)
  have hratioHigh : (N : ℝ) / L ≤ (N : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog
  have hmlo : (N : ℝ) / L ≤ m := Nat.le_ceil _
  have hmhi : (m : ℝ) < (N : ℝ) / L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmp : (0 : ℝ) < m := by linarith
  have hmNat : 0 < m := by exact_mod_cast hmp
  have hmN : m ≤ N := by exact_mod_cast (show (m : ℝ) ≤ N by linarith)
  refine ⟨hmNat, hmN, hmlo, by linarith, ?_⟩
  apply (div_le_iff₀ hmp).mpr
  have hmul : (N : ℝ) ≤ (m : ℝ) * L := (div_le_iff₀ hL).mp hmlo
  dsimp [L] at hmul ⊢
  nlinarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszNumericalErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

lemma halasz_numerical_errors {N m : ℕ} {C H : ℝ}
    (hN : 3 ≤ N) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hlog : 1 ≤ Real.log (N : ℝ)) (hm : 0 < m)
    (hml : (m : ℝ) ≤ 2 * ((N : ℝ) / Real.log (N : ℝ) ^ 4))
    (hmu : ((N : ℝ) + 1 / 2) / m ≤ 2 * Real.log (N : ℝ) ^ 4) :
    C * N * (H * Real.log N) * Real.log N /
        (((m : ℝ) / ((N : ℝ) + 1 / 2)) * Real.log N ^ 8) +
      C * m * Real.log (3 * N) ^ 2 ≤ (2 * C * H + 8 * C) * N := by
  let ℓ := Real.log (N : ℝ)
  have hℓ : 1 ≤ ℓ := hlog
  have hℓ0 : 0 < ℓ := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfac : ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) ≤ 2 * ℓ ^ 8 := by
    calc
      _ ≤ ℓ ^ 2 * (2 * ℓ ^ 4) := mul_le_mul_of_nonneg_left hmu (sq_nonneg _)
      _ = 2 * ℓ ^ 6 := by ring
      _ ≤ 2 * ℓ ^ 8 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hℓ (by norm_num : (6 : ℕ) ≤ 8)) (by norm_num)
  have hfacdiv : ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) / ℓ ^ 8 ≤ 2 :=
    (div_le_iff₀ (pow_pos hℓ0 8)).mpr hfac
  have htail : C * N * (H * ℓ) * ℓ /
      (((m : ℝ) / ((N : ℝ) + 1 / 2)) * ℓ ^ 8) ≤ 2 * C * H * N := by
    calc
      _ = (C * N * H) * (ℓ ^ 2 * (((N : ℝ) + 1 / 2) / m) / ℓ ^ 8) := by
        field_simp
      _ ≤ (C * N * H) * 2 := mul_le_mul_of_nonneg_left hfacdiv (by positivity)
      _ = _ := by ring
  have hlog3 : 0 ≤ Real.log (3 * (N : ℝ)) := by
    apply Real.log_nonneg
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog3u : Real.log (3 * (N : ℝ)) ≤ 2 * ℓ := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have : Real.log 3 ≤ ℓ := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith
  have hboundary : C * m * Real.log (3 * (N : ℝ)) ^ 2 ≤ 8 * C * N := by
    calc
      _ ≤ C * (2 * ((N : ℝ) / ℓ ^ 4)) * (2 * ℓ) ^ 2 := by gcongr
      _ = 8 * C * N / ℓ ^ 2 := by field_simp; ring
      _ ≤ 8 * C * N := div_le_self (by positivity) (one_le_pow₀ hℓ)
  change C * N * (H * ℓ) * ℓ /
      (((m : ℝ) / ((N : ℝ) + 1 / 2)) * ℓ ^ 8) +
      C * m * Real.log (3 * (N : ℝ)) ^ 2 ≤ _
  linarith

end TwoPointCorrelations

end OAI

end
