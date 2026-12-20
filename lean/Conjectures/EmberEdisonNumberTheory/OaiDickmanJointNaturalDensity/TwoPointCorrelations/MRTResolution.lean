import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTGeneralSmallEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.MRTBoundaryMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.ModFivePerronInversion
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Int
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.OscillatoryThetaError
import Mathlib.NumberTheory.Chebyshev
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.TwoPointCorrelations.SieveScale
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPrimeTheta.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimeLogWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0

lemma halasz_prime_log_weight_split (n : ℕ) :
    halaszPrimeLogWeight n = modFiveLogWeight true n + modFiveLogWeight false n := by
  by_cases hn : n.Prime <;> by_cases hr : n % 5 = 1 <;>
    simp [halaszPrimeLogWeight, modFiveLogWeight, ModFivePrime, hn, hr]

lemma halasz_prime_theta_split (x : ℝ) :
    partialCoefficientSum halaszPrimeLogWeight x = modFiveTheta true x + modFiveTheta false x := by
  unfold partialCoefficientSum modFiveTheta
  simp_rw [halasz_prime_log_weight_split, sum_add_distrib]

theorem ModFiveThetaInput.halasz_prime_tail_error (hP : ModFiveThetaInput) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ a x : ℝ, 2 ≤ a → a ≤ x →
      |partialCoefficientSum halaszPrimeLogWeight x - x| ≤
        (K * Real.exp (-c * Real.sqrt (Real.log a))) * x / Real.log x ^ 2 := by
  obtain ⟨c, C, hc, hC, htheta⟩ := hP
  refine ⟨c / 2, 48 * C / (c / 2) ^ 4, by positivity, by positivity, ?_⟩
  intro a x ha hax
  have hx : 2 ≤ x := ha.trans hax
  have hxp : 0 < x := by linarith
  have hap : 0 < a := by linarith
  have hx1 : 1 < x := by linarith
  have hsum : |partialCoefficientSum halaszPrimeLogWeight x - x| ≤
      2 * C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [halasz_prime_theta_split]
    have he : modFiveTheta true x + modFiveTheta false x - x =
        (modFiveTheta true x - modFiveDensity true * x) +
          (modFiveTheta false x - modFiveDensity false * x) := by
      norm_num [modFiveDensity]
      ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (htheta true x hx)
      (htheta false x hx)).trans_eq (by ring))
  have hhalf : 0 < c / 2 := by positivity
  have hpoly := exp_neg_sqrt_log_le (c / 2) x hhalf hx1
  have hmono : Real.exp (-(c / 2) * Real.sqrt (Real.log x)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log a)) := by
    apply Real.exp_le_exp.mpr
    have hs := Real.sqrt_le_sqrt (Real.log_le_log hap hax)
    nlinarith
  have hexp : Real.exp (-c * Real.sqrt (Real.log x)) =
      Real.exp (-(c / 2) * Real.sqrt (Real.log x)) *
        Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply hsum.trans
  rw [hexp]
  have hb := mul_le_mul hpoly hmono (Real.exp_pos _).le (by positivity)
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * C * x by positivity)
  convert hh using 1
  ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszNearDiscrepancy.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Filter
open scoped ComplexConjugate Classical

noncomputable def halaszPrimeDiscrepancy (F : ℕ → ℂ) (t : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p

lemma halasz_one_sub_norm_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - z‖ ^ 2 ≤ 2 * (1 - z.re) := by
  have hs : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im] at hs ⊢
  nlinarith

lemma halasz_prime_unit_bound (F : ℕ → ℂ) (hF : OneBounded F)
    (t : ℝ) {N p : ℕ} (hp : p ∈ primesUpTo N) :
    ‖F p * conj (mrtArchimedeanTwist t p)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj, mrtArchimedeanTwist_norm, mul_one]
  exact hF p (mem_filter.mp hp).2.pos

lemma halasz_masked_discrepancy_split (F : ℕ → ℂ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (t : ℝ) (N : ℕ) :
    halaszPrimeDiscrepancy (mrtMissingCoefficient F Q) t N =
      (∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q), (1 : ℝ) / p) +
      ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
        ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p := by
  unfold halaszPrimeDiscrepancy
  rw [← sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)]
  congr 1 <;> apply sum_congr rfl
  · intro p hp
    obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
    rw [mrtMissingCoefficient, mrtPrimeMask_prime Q hQ (mem_filter.mp hpN).2,
      ite_eq_left hpQ]
    simp
  · intro p hp
    obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
    rw [mrtMissingCoefficient, mrtPrimeMask_prime Q hQ (mem_filter.mp hpN).2,
      ite_eq_right hpQ]
    simp

lemma halasz_undeleted_discrepancy_sq (F : ℕ → ℂ) (hF : OneBounded F)
    (Q : Finset ℕ) (t : ℝ) (N : ℕ) :
    (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
      ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p) ^ 2 ≤
      2 * (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p) *
        squaredDistance F (mrtArchimedeanTwist t) N := by
  let S := (primesUpTo N).filter (fun p => p ∉ Q)
  have hdef (p : ℕ) (hp : p ∈ primesUpTo N) :
      0 ≤ 1 - (F p * conj (mrtArchimedeanTwist t p)).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (halasz_prime_unit_bound F hF t hp))
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun p => ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / (p : ℝ))
    (f := fun p => (1 : ℝ) / p)
    (g := fun p => 2 * (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p)
    (fun _ _ => by positivity)
    (fun p hp => div_nonneg (mul_nonneg (by norm_num) (hdef p (mem_filter.mp hp).1))
      (Nat.cast_nonneg p)) (fun p hp => ?_)
  · have hd : (∑ p ∈ S, (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p) ≤
        squaredDistance F (mrtArchimedeanTwist t) N := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      exact div_nonneg (hdef p hp) (Nat.cast_nonneg p)
    have he : (∑ p ∈ S, 2 * (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p) =
        2 * ∑ p ∈ S, (1 - (F p * conj (mrtArchimedeanTwist t p)).re) / p := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [he] at hh
    exact hh.trans (by
      have h := mul_le_mul_of_nonneg_left hd
        (show 0 ≤ 2 * ∑ p ∈ S, (1 : ℝ) / p by positivity)
      convert h using 1
      ring)
  · have hsq := halasz_one_sub_norm_sq (halasz_prime_unit_bound F hF t (mem_filter.mp hp).1)
    rw [div_pow]
    apply (div_le_div_of_nonneg_right hsq (sq_nonneg (p : ℝ))).trans_eq
    ring

lemma halasz_near_discrepancy_numeric (L A B Z D : ℝ) (hL : 0 ≤ L)
    (hAB : A ≤ B)
    (hAhi : A ≤ 51 / 100 * L) (hBhi : B ≤ 101 / 100 * L)
    (hD : D ≤ L / 8) (hZsq : Z ^ 2 ≤ 2 * (B - A) * D) :
    A + Z ≤ 7 / 8 * L := by
  have hm := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * (B - A))
  have hprod : 0 ≤ (A - 51 / 100 * L) * (A - 99 / 100 * L) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  by_contra hh
  have hz : 7 / 8 * L - A < Z := by linarith
  have hz0 : 0 ≤ 7 / 8 * L - A := by linarith
  have hs := mul_self_lt_mul_self hz0 hz
  nlinarith


theorem halasz_near_masked_discrepancy :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      halaszPrimeDiscrepancy (mrtMissingCoefficient F Q) t N ≤
        7 / 8 * Real.log (Real.log N) := by
  obtain ⟨C, hC⟩ := primeReciprocalInput
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (100 * |C|))
  filter_upwards [hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll] with N hl hllN
  dsimp only [Function.comp_def] at hllN
  intro F hF Q hQ hcut t hD
  let L := Real.log (Real.log N)
  let A := ∑ p ∈ (primesUpTo N).filter (fun p => p ∈ Q), (1 : ℝ) / p
  let B := ∑ p ∈ primesUpTo N, (1 : ℝ) / p
  let Z := ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q),
    ‖1 - F p * conj (mrtArchimedeanTwist t p)‖ / p
  have hL : 0 ≤ L := by dsimp [L]; linarith [abs_nonneg C]
  have hCsmall : C ≤ L / 100 := by dsimp [L]; linarith [le_abs_self C]
  have hN1 : 1 < (N : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg N)).mp (by linarith)
  have hN2 : (2 : ℝ) ≤ N := by
    have : 2 ≤ N := by exact_mod_cast hN1
    exact_mod_cast this
  have hB : B ≤ 101 / 100 * L := by
    have hh := (abs_le.mp (hC N hN2)).2
    rw [mrt_sievePrimesUpTo_nat] at hh
    dsimp [B, L]
    linarith
  have hsqrt : 2 ≤ Real.sqrt (Real.log N) := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ Real.log N)
    have hn := Real.sqrt_nonneg (Real.log N)
    nlinarith
  have hY2 : 2 ≤ Real.exp (Real.sqrt (Real.log N)) := by
    linarith [Real.add_one_le_exp (Real.sqrt (Real.log N))]
  have hA : A ≤ 51 / 100 * L := by
    have hsub : (primesUpTo N).filter (fun p => p ∈ Q) ⊆
        sievePrimesUpTo (Real.exp (Real.sqrt (Real.log N))) := by
      intro p hp
      obtain ⟨hpN, hpQ⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff (by positivity)).mpr
        (hcut p hpQ)), (mem_filter.mp hpN).2⟩
    have ha := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => (1 : ℝ) / p) (by intros; positivity)
    have hb := (abs_le.mp (hC _ hY2)).2
    rw [Real.log_exp, Real.log_sqrt (by linarith : 0 ≤ Real.log N)] at hb
    dsimp [A, L] at *
    linarith
  have hmass : (∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p) = B - A := by
    have hh := sum_filter_add_sum_filter_not (primesUpTo N) (fun p => p ∈ Q)
      (fun p : ℕ => (1 : ℝ) / p)
    dsimp [A, B]
    linarith
  have hAB : A ≤ B := by
    have hh : 0 ≤ ∑ p ∈ (primesUpTo N).filter (fun p => p ∉ Q), (1 : ℝ) / p := by positivity
    rw [hmass] at hh
    linarith
  have hZ := halasz_undeleted_discrepancy_sq F hF Q t N
  rw [hmass] at hZ
  have hh := halasz_near_discrepancy_numeric L A B Z
    (squaredDistance F (mrtArchimedeanTwist t) N) hL hAB hA hB hD hZ
  simpa only [halasz_masked_discrepancy_split F Q hQ t N, A, Z] using hh

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszUnitCorrection.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszUnitCorrectionLocal (F : ℕ → ℂ) (p k : ℕ) : ℂ :=
  if k = 0 then 1 else F (p ^ k) - F (p ^ (k - 1))

noncomputable def halaszUnitCorrection (F : ℕ → ℂ) : ℕ → ℂ :=
  fromPrimePowers (halaszUnitCorrectionLocal F)

@[simp] lemma halaszUnitCorrectionLocal_zero (F : ℕ → ℂ) (p : ℕ) :
    halaszUnitCorrectionLocal F p 0 = 1 := by simp [halaszUnitCorrectionLocal]

lemma halaszUnitCorrectionLocal_succ (F : ℕ → ℂ) (p k : ℕ) :
    halaszUnitCorrectionLocal F p (k + 1) = F (p ^ (k + 1)) - F (p ^ k) := by
  simp [halaszUnitCorrectionLocal]

lemma halasz_unit_correction_prime_pow (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    halaszUnitCorrection F (p ^ k) = halaszUnitCorrectionLocal F p k :=
  fromPrimePowers_prime_pow _ (halaszUnitCorrectionLocal_zero F) hp k

lemma halasz_unit_correction_prime (F : ℕ → ℂ) (hF : F 1 = 1)
    {p : ℕ} (hp : p.Prime) : halaszUnitCorrection F p = F p - 1 := by
  simpa [halaszUnitCorrectionLocal, hF] using halasz_unit_correction_prime_pow F hp 1

lemma halasz_unit_correction_local_sum (F : ℕ → ℂ) (hF : F 1 = 1) (p k : ℕ) :
    (∑ i ∈ range (k + 1), halaszUnitCorrectionLocal F p i) = F (p ^ k) := by
  induction k with
  | zero => simp [hF]
  | succ k ih =>
    rw [sum_range_succ, ih, halaszUnitCorrectionLocal_succ]
    ring

lemma halasz_unit_correction_convolution (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) :
    mrtArithmetic (halaszUnitCorrection F) * mrtArithmetic (fun _ => 1) = mrtArithmetic F := by
  have hh : (mrtArithmetic (halaszUnitCorrection F)).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  have hu : (mrtArithmetic (fun _ => (1 : ℂ))).IsMultiplicative :=
    mrtArithmetic_isMultiplicative _ (fun _ _ _ _ _ => (one_mul (1 : ℂ)).symm) rfl
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (hh.mul hu)
    _ (mrtArithmetic_isMultiplicative F hF hF1)).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (halaszUnitCorrection F) a * mrtArithmetic (fun _ => 1) b),
    Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k + 1), halaszUnitCorrectionLocal F p i := by
      apply sum_congr rfl
      intro i hi
      have hik : i ≤ k := by have := mem_range.mp hi; omega
      rw [mrtArithmetic_apply_pos _ (pow_pos hp.pos i), Nat.pow_div hik hp.pos,
        mrtArithmetic_apply_pos _ (pow_pos hp.pos (k - i)), mul_one,
        halasz_unit_correction_prime_pow F hp]
    _ = _ := by rw [halasz_unit_correction_local_sum F hF1,
      mrtArithmetic_apply_pos _ (pow_pos hp.pos k)]

lemma halasz_unit_correction_divisor_sum (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) {n : ℕ} (hn : 0 < n) :
    F n = ∑ d ∈ n.divisors, halaszUnitCorrection F d := by
  have he := congrArg (fun a : ArithmeticFunction ℂ => a n)
    (halasz_unit_correction_convolution F hF hF1)
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b => mrtArithmetic (halaszUnitCorrection F) a * mrtArithmetic (fun _ => 1) b),
    mrtArithmetic_apply_pos _ hn] at he
  rw [← he]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd0 := Nat.pos_of_dvd_of_pos hdn hn
  have hquot : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd0
  rw [mrtArithmetic_apply_pos _ hd0, mrtArithmetic_apply_pos _ hquot, mul_one]

lemma halasz_unit_correction_local_bound (F : ℕ → ℂ) (hF : OneBounded F)
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ‖halaszUnitCorrectionLocal F p k‖ ≤ 2 := by
  rw [halaszUnitCorrectionLocal, ite_eq_right hk.ne']
  exact (norm_sub_le _ _).trans (by
    linarith [hF (p ^ k) (pow_pos hp.pos k), hF (p ^ (k - 1)) (pow_pos hp.pos _)])

lemma halasz_unit_correction_prefix (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, F n) =
      ∑ d ∈ Icc 1 N, (N / d : ℕ) * halaszUnitCorrection F d := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, halaszUnitCorrection F p.1 := by
      apply sum_congr rfl
      intro n hn
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => halaszUnitCorrection F a)]
      exact halasz_unit_correction_divisor_sum F hF hF1 (mem_Icc.mp hn).1
    _ = ∑ p ∈ halaszHyperbola N, halaszUnitCorrection F p.1 :=
      halasz_sum_divisorsAntidiagonal (fun a _ => halaszUnitCorrection F a) N
    _ = _ := by
      rw [halasz_hyperbola_rows (fun a _ => halaszUnitCorrection F a) N]
      apply sum_congr rfl
      intro d _
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPositiveLog.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimePowerLog (n : ℕ) : ℝ :=
  if IsPrimePow n then 2 * Real.log n else 0

lemma halaszPrimePowerLog_nonneg (n : ℕ) : 0 ≤ halaszPrimePowerLog n := by
  unfold halaszPrimePowerLog
  split_ifs with h
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast h.one_lt.le))
  · exact le_rfl

lemma halasz_log_factorization (n : ℕ) (hn : n ≠ 0) :
    Real.log n = ∑ p ∈ n.factorization.support, Real.log ((p ^ n.factorization p : ℕ) : ℝ) := by
  have he := Nat.prod_factorization_pow_eq_self hn
  calc
    _ = Real.log ((n.factorization.prod (fun p k => p ^ k) : ℕ) : ℝ) := by rw [he]
    _ = Real.log (∏ p ∈ n.factorization.support, ((p ^ n.factorization p : ℕ) : ℝ)) := by
      simp only [Finsupp.prod, Nat.cast_prod]
    _ = _ := Real.log_prod (fun p hp => by
      exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors
        (by simpa only [Nat.support_factorization] using hp)).ne_zero)

lemma halasz_unit_correction_log_bound (F : ℕ → ℂ) (hF : OneBounded F) (n : ℕ) :
    ‖halaszUnitCorrection F n‖ * Real.log n ≤
      ∑ d ∈ n.divisors, halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ := by
  by_cases hn : n = 0
  · subst n
    simp
  let S := n.factorization.support
  let v := fun p => p ^ n.factorization p
  have hp (p : ℕ) (h : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa only [S, Nat.support_factorization] using h)
  have hk (p : ℕ) (h : p ∈ S) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hpower (p : ℕ) (h : p ∈ S) : IsPrimePow (v p) :=
    ⟨p, n.factorization p, (hp p h).prime, hk p h, rfl⟩
  have hvpos (p : ℕ) (h : p ∈ S) : 0 < v p := pow_pos (hp p h).pos _
  have hnorm (p : ℕ) (h : p ∈ S) :
      ‖halaszUnitCorrection F n‖ ≤ 2 * ‖halaszUnitCorrection F (n / v p)‖ := by
    have hquot : 0 < n / v p := Nat.ordCompl_pos p hn
    have hcop := (Nat.coprime_ordCompl (hp p h) hn).pow_left (n.factorization p)
    have he := fromPrimePowers_multiplicative (halaszUnitCorrectionLocal F)
      (v p) (n / v p) (hvpos p h) hquot hcop
    change halaszUnitCorrection F (v p * (n / v p)) =
      halaszUnitCorrection F (v p) * halaszUnitCorrection F (n / v p) at he
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at he
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by rw [halasz_unit_correction_prime_pow F (hp p h)];
          exact halasz_unit_correction_local_bound F hF (hp p h) (hk p h)) (norm_nonneg _)
  have hinj : Set.InjOn v (S : Set ℕ) := by
    intro p hpS q hqS he
    exact ((hp p hpS).pow_inj' (hp q hqS) (hk p hpS).ne' (hk q hqS).ne' he).1
  have hsub : S.image v ⊆ n.divisors.filter IsPrimePow := by
    intro d hd
    obtain ⟨p, hpS, rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.ordProj_dvd n p, hn⟩, hpower p hpS⟩
  calc
    _ = ∑ p ∈ S, ‖halaszUnitCorrection F n‖ * Real.log (v p) := by
      rw [halasz_log_factorization n hn, mul_sum]
    _ ≤ ∑ p ∈ S, halaszPrimePowerLog (v p) * ‖halaszUnitCorrection F (n / v p)‖ := by
      apply sum_le_sum
      intro p hpS
      rw [halaszPrimePowerLog, ite_eq_left (hpower p hpS)]
      have hl : 0 ≤ Real.log (v p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (hpower p hpS).one_lt.le)
      nlinarith [mul_le_mul_of_nonneg_right (hnorm p hpS) hl]
    _ = ∑ d ∈ S.image v, halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      (sum_image (f := fun d : ℕ => halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖) hinj).symm
    _ ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
        halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg
        (halaszPrimePowerLog_nonneg d) (norm_nonneg _))
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hd : IsPrimePow d <;> simp [halaszPrimePowerLog, hd]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszPrimePowerLogBound.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszPrimePowerLogConstant : ℝ :=
  2 * Real.log 4 + 32 / Real.log 2

lemma halasz_log_sq_sqrt (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt x * Real.log x ^ 2 ≤ 8 * x := by
  have hs1 : 1 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hx)
  have hh := log_sq_le_two_mul (Real.sqrt x) hs1
  rw [Real.log_sqrt (by linarith : 0 ≤ x)] at hh
  have hm := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg x)
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x)]

lemma halasz_prime_power_log_term (N n : ℕ) (hN : 1 ≤ N)
    (hn : n ∈ Icc 1 N) :
    halaszPrimePowerLog n ≤ (2 * Real.log N / Real.log 2) * ArithmeticFunction.vonMangoldt n := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hnpp : IsPrimePow n
  · have hn1 : n ≠ 1 := (ne_of_gt hnpp.one_lt)
    have hmin : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
    have hΛ : Real.log 2 ≤ ArithmeticFunction.vonMangoldt n := by
      rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hnpp]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hmin)
    have hln : Real.log (n : ℝ) ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) (by exact_mod_cast (mem_Icc.mp hn).2)
    rw [halaszPrimePowerLog, ite_eq_left hnpp]
    have hh := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ 2 * Real.log N / Real.log 2 by positivity)
    have he : (2 * Real.log N / Real.log 2) * Real.log 2 = 2 * Real.log N := by field_simp
    rw [he] at hh
    linarith
  · rw [halaszPrimePowerLog, ite_eq_right hnpp]
    exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg

lemma halasz_prime_power_log_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, halaszPrimePowerLog n) ≤ halaszPrimePowerLogConstant * N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hset : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  have hsplit : (∑ n ∈ Icc 1 N, halaszPrimePowerLog n) ≤
      2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta,
      Nat.floor_natCast, hset, mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases hp : n.Prime
    · simp [hp, halaszPrimePowerLog, hp.prime.isPrimePow]
    · simpa only [hp, not_false_eq_true, ite_false, ite_true, zero_add] using
        halasz_prime_power_log_term N n hN hn
  have htheta := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
  have htail := Chebyshev.psi_sub_theta_le hNr
  have hsq := halasz_log_sq_sqrt N hNr
  calc
    _ ≤ 2 * Chebyshev.theta N + (2 * Real.log N / Real.log 2) *
        (Chebyshev.psi N - Chebyshev.theta N) := hsplit
    _ ≤ 2 * (Real.log 4 * N) + (2 * Real.log N / Real.log 2) *
        (2 * Real.sqrt N * Real.log N) := by gcongr
    _ = 2 * (Real.log 4 * N) + (4 / Real.log 2) * (Real.sqrt N * Real.log N ^ 2) := by ring
    _ ≤ 2 * (Real.log 4 * N) + (4 / Real.log 2) * (8 * N) := by gcongr
    _ = _ := by unfold halaszPrimePowerLogConstant; ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTFrequencyPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

noncomputable def mrtSmallFrequencyBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
  {t | ∀ k ∈ K j, ‖Q j k t‖ ≤ A j k}

noncomputable def mrtFirstSmallBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
  mrtSmallFrequencyBand K Q A j \ ⋃ i ∈ range j, mrtSmallFrequencyBand K Q A i

noncomputable def mrtNoSmallBand {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) : Set ℝ :=
  (⋃ j ∈ range J, mrtSmallFrequencyBand K Q A j)ᶜ

lemma mrt_small_frequency_band_measurable {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (j : ℕ) :
    MeasurableSet (mrtSmallFrequencyBand K Q A j) := by
  have he : mrtSmallFrequencyBand K Q A j =
      ⋂ k ∈ K j, {t | ‖Q j k t‖ ≤ A j k} := by
    ext t
    simp [mrtSmallFrequencyBand]
  rw [he]
  exact (K j).measurableSet_biInter (fun k _ =>
    (isClosed_le (hQ j k).norm continuous_const).measurableSet)

lemma mrt_first_small_band_measurable {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (j : ℕ) :
    MeasurableSet (mrtFirstSmallBand K Q A j) :=
  (mrt_small_frequency_band_measurable K Q A hQ j).diff
    ((range j).measurableSet_biUnion (fun i _ =>
      mrt_small_frequency_band_measurable K Q A hQ i))

lemma mrt_no_small_band_measurable {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (J : ℕ) :
    MeasurableSet (mrtNoSmallBand K Q A J) :=
  ((range J).measurableSet_biUnion (fun j _ =>
    mrt_small_frequency_band_measurable K Q A hQ j)).compl

lemma mrt_first_small_band_disjoint {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (mrtFirstSmallBand K Q A i) (mrtFirstSmallBand K Q A j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨mem_range.mpr hlt, hi.1⟩⟩)
  · exact hi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hgt, hj.1⟩⟩)

theorem mrt_frequency_partition {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) (S : Set ℝ) :
    S = (S ∩ mrtNoSmallBand K Q A J) ∪
      ⋃ j ∈ range J, S ∩ mrtFirstSmallBand K Q A j := by
  ext t
  constructor
  · intro ht
    by_cases he : ∃ j < J, t ∈ mrtSmallFrequencyBand K Q A j
    · right
      let j := Nat.find he
      have hj := Nat.find_spec he
      apply Set.mem_iUnion.mpr
      refine ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hj.1, ht, hj.2, ?_⟩⟩
      intro hprev
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hprev
      obtain ⟨hij, hit⟩ := Set.mem_iUnion.mp hi
      have hil : i < j := mem_range.mp hij
      exact Nat.find_min he hil ⟨hil.trans hj.1, hit⟩
    · left
      refine ⟨ht, ?_⟩
      intro hsmall
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsmall
      obtain ⟨hjJ, hjt⟩ := Set.mem_iUnion.mp hj
      exact he ⟨j, mem_range.mp hjJ, hjt⟩
  · rintro (ht | ht)
    · exact ht.1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
      obtain ⟨_, hjt⟩ := Set.mem_iUnion.mp hj
      exact hjt.1

theorem mrt_later_band_large_witness {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {j : ℕ} (hj : 0 < j)
    {t : ℝ} (ht : t ∈ mrtFirstSmallBand K Q A j) :
    ∃ k ∈ K (j - 1), A (j - 1) k < ‖Q (j - 1) k t‖ := by
  have hn : t ∉ mrtSmallFrequencyBand K Q A (j - 1) := by
    intro hsmall
    exact ht.2 (Set.mem_iUnion.mpr ⟨j - 1,
      Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega), hsmall⟩⟩)
  simp only [mrtSmallFrequencyBand, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hn
  exact hn

theorem mrt_no_small_band_large_witness {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) {J j : ℕ} (hj : j < J)
    {t : ℝ} (ht : t ∈ mrtNoSmallBand K Q A J) :
    ∃ k ∈ K j, A j k < ‖Q j k t‖ := by
  have hn : t ∉ mrtSmallFrequencyBand K Q A j := by
    intro hsmall
    exact ht (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨mem_range.mpr hj, hsmall⟩⟩)
  simp only [mrtSmallFrequencyBand, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hn
  exact hn

theorem mrt_frequency_partition_integral {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) (J : ℕ) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S) :
    (∫ t in S, f t) = (∫ t in S ∩ mrtNoSmallBand K Q A J, f t) +
      ∑ j ∈ range J, ∫ t in S ∩ mrtFirstSmallBand K Q A j, f t := by
  let E := S ∩ mrtNoSmallBand K Q A J
  let B := fun j => S ∩ mrtFirstSmallBand K Q A j
  have hBsub (j : ℕ) : B j ⊆ S := Set.inter_subset_left
  have hBmeas (j : ℕ) : MeasurableSet (B j) :=
    hS.inter (mrt_first_small_band_measurable K Q A hQ j)
  have hBdis : Set.Pairwise (↑(range J)) (fun i j => Disjoint (B i) (B j)) := by
    intro i _ j _ hij
    exact (mrt_first_small_band_disjoint K Q A hij).mono
      Set.inter_subset_right Set.inter_subset_right
  have hsum := integral_biUnion_finset (range J) (fun j _ => hBmeas j) hBdis
    (fun j _ => hf.mono_set (hBsub j))
  have hdis : Disjoint E (⋃ j ∈ range J, B j) := by
    apply Set.disjoint_left.mpr
    intro t ht hU
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
    obtain ⟨hjJ, hjt⟩ := Set.mem_iUnion.mp hj
    exact ht.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjJ, hjt.2.1⟩⟩)
  have hUsub : (⋃ j ∈ range J, B j) ⊆ S := by
    intro t ht
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    obtain ⟨_, hjt⟩ := Set.mem_iUnion.mp hj
    exact hjt.1
  conv_lhs => rw [mrt_frequency_partition K Q A J S]
  rw [setIntegral_union hdis ((range J).measurableSet_biUnion (fun j _ => hBmeas j))
    (hf.mono_set Set.inter_subset_left) (hf.mono_set hUsub), hsum]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTFrequencyCover.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

lemma mrt_nonnegative_integral_cover {ι : Type*} (I : Finset ι)
    (E : ι → Set ℝ) (hE : ∀ i ∈ I, MeasurableSet (E i)) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S)
    (hf0 : ∀ t ∈ S, 0 ≤ f t) (hcover : ∀ t ∈ S, ∃ i ∈ I, t ∈ E i) :
    (∫ t in S, f t) ≤ ∑ i ∈ I, ∫ t in S ∩ E i, f t := by
  have hi (i : ι) (hmem : i ∈ I) : IntegrableOn ((E i).indicator f) S :=
    hf.indicator (hE i hmem)
  calc
    _ ≤ ∫ t in S, ∑ i ∈ I, (E i).indicator f t := by
      apply setIntegral_mono_on hf (integrable_finsetSum I hi) hS
      intro t ht
      obtain ⟨i, hiI, hit⟩ := hcover t ht
      calc
        f t = (E i).indicator f t := (Set.indicator_of_mem hit f).symm
        _ ≤ ∑ i ∈ I, (E i).indicator f t := by
          apply single_le_sum _ hiI
          intro k _
          by_cases hk : t ∈ E k
          · rw [Set.indicator_of_mem hk f]
            exact hf0 t ht
          · rw [Set.indicator_of_notMem hk f]
    _ = ∑ i ∈ I, ∫ t in S, (E i).indicator f t := integral_finsetSum I hi
    _ = _ := by
      apply sum_congr rfl
      intro i hiI
      exact setIntegral_indicator (hE i hiI)

theorem mrt_later_band_integral_cover {κ : Type*} (K : ℕ → Finset κ)
    (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ)
    (hQ : ∀ j k, Continuous (Q j k)) {j : ℕ} (hj : 0 < j)
    {S : Set ℝ} (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : IntegrableOn f S)
    (hf0 : ∀ t ∈ S, 0 ≤ f t) :
    (∫ t in S ∩ mrtFirstSmallBand K Q A j, f t) ≤
      ∑ k ∈ K (j - 1),
        ∫ t in (S ∩ mrtFirstSmallBand K Q A j) ∩
          {t | A (j - 1) k < ‖Q (j - 1) k t‖}, f t := by
  apply mrt_nonnegative_integral_cover (K (j - 1))
    (fun k => {t | A (j - 1) k < ‖Q (j - 1) k t‖})
    (fun k _ => (isOpen_lt continuous_const (hQ (j - 1) k).norm).measurableSet)
    (hS.inter (mrt_first_small_band_measurable K Q A hQ j)) f
    (hf.mono_set Set.inter_subset_left) (fun t ht => hf0 t ht.1)
  intro t ht
  exact mrt_later_band_large_witness K Q A hj ht.2

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTWitnessedEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_witnessed_cofactor_energy {κ β : Type*}
    (K : Finset κ) (Q : κ → ℝ → ℂ) (A lower : κ → ℝ)
    (P : Finset ℕ) (F : ℕ → ℂ) (hF : OneBounded F)
    {N : ℕ} (hN : 0 < N) (hlower : ∀ k ∈ K, 1 ≤ lower k)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hPprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (a : β → ℕ → ℂ) (ha : ∀ b ∈ B, ∀ p ∈ Pprev b, ‖a b p‖ ≤ 1)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Set.Ioc (-T) T) (hQ : ∀ k ∈ K, Continuous (Q k))
    (hsmall : ∀ k ∈ K, ∀ t ∈ S, ‖Q k t‖ ≤ A k)
    (hcover : ∀ t ∈ S, ∃ b ∈ B, V b ≤
      ‖mrtExponentialPolynomial (Pprev b) (fun p => a b p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in S, ‖∑ k ∈ K, Q k t * mrtCofactorPolynomial P F N (lower k) t‖ ^ 2) ≤
      ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((mrtAmplificationOrder ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * mrtAmplificationOrder ⌈Y b⌉₊ (lower k))) := by
  let R : κ → ℝ → ℂ := fun k => mrtCofactorPolynomial P F N (lower k)
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * R k t
  let E : β → Set ℝ := fun b => {t | V b ≤
    ‖mrtExponentialPolynomial (Pprev b) (fun p => a b p / (p : ℂ))
      (fun p => -Real.log (p : ℝ)) t‖}
  have hR (k : κ) (hk : k ∈ K) : Continuous (R k) := by
    have he : R k = mrtExponentialPolynomial
        (Ioc ⌊(N : ℝ) / lower k⌋₊ ⌊(2 * N : ℝ) / lower k⌋₊)
        (fun n => (F n / ((finitePrimeDivisorCount P n + 1 : ℕ) : ℂ)) / (n : ℂ))
        (fun n => -Real.log (n : ℝ)) :=
      funext (mrt_cofactor_exponential_polynomial P F N (hlower k hk))
    rw [he]
    exact mrtExponentialPolynomial_continuous _ _ _
  have hG : Continuous G := continuous_finsetSum K (fun k hk => (hQ k hk).mul (hR k hk))
  have hE (b : β) : MeasurableSet (E b) :=
    (isClosed_le continuous_const
      (mrtExponentialPolynomial_continuous _ _ _).norm).measurableSet
  have hiG : IntegrableOn (fun t => ‖G t‖ ^ 2) S :=
    mrt_continuous_square_integrable hG hT.le hST
  change (∫ t in S, ‖G t‖ ^ 2) ≤ _
  apply (mrt_nonnegative_integral_cover B E (fun b _ => hE b) hS
    (fun t => ‖G t‖ ^ 2) hiG (fun _ _ => sq_nonneg _) hcover).trans
  apply sum_le_sum
  intro b hb
  change (∫ t in S ∩ E b, ‖∑ k ∈ K, Q k t * R k t‖ ^ 2) ≤ _
  have hsub : S ∩ E b ⊆ Set.Ioc (-T) T := Set.inter_subset_left.trans hST
  apply (mrt_restricted_product_sum_energy_local K Q R hR A hT.le hsub
    (fun k hk t ht => hsmall k hk t ht.1)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact mrt_real_short_class_cofactor_energy (Pprev b) P (hPprev b hb) (hY b hb)
    (hprevbin b hb) hN (a b) (ha b hb) F hF (hlower k hk) hT (hV b hb)
    hsub (fun t ht => ht.2)

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTGeneralWitnessed.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset MeasureTheory
open scoped Classical

theorem mrt_general_typical_witnessed_energy {ι κ β : Type*} [DecidableEq κ]
    (J : Finset ι) (P : ι → Finset ℕ)
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdis : Set.PairwiseDisjoint (J : Set ι) P) {j : ι} (hj : j ∈ J)
    (K : Finset κ) (bin : ℕ → κ) (hbin : ∀ p ∈ P j, bin p ∈ K)
    (lower : κ → ℝ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 1 ≤ δ) (hδ2 : δ ≤ 2)
    (hL : ∀ p ∈ P j, lower (bin p) ≤ p ∧ (p : ℝ) ≤ δ * lower (bin p))
    (hlow : ∀ k ∈ K, 1 ≤ lower k)
    (F : ℕ → ℂ)
    (hF : Multiplicative F)
    (hFb : OneBounded F)
    (B : Finset β) (Pprev : β → Finset ℕ) (Y : β → ℝ)
    (hY : ∀ b ∈ B, 1 < Y b)
    (hprev : ∀ b ∈ B, ∀ p ∈ Pprev b, p.Prime)
    (hprevbin : ∀ b ∈ B, ∀ p ∈ Pprev b, Y b ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y b)
    (V : β → ℝ) (hV : ∀ b ∈ B, 0 < V b)
    {T : ℝ} (hT : 0 < T) {E : Set ℝ} (hE : MeasurableSet E)
    (hET : E ⊆ Set.Ioc (-T) T) (A : κ → ℝ)
    (hsmall : ∀ k ∈ K, ∀ t ∈ E,
      ‖mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
        (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t‖ ≤ A k)
    (hcover : ∀ t ∈ E, ∃ b ∈ B, V b ≤
      ‖mrtExponentialPolynomial (Pprev b) (fun p => F p / (p : ℂ))
        (fun p => -Real.log (p : ℝ)) t‖) :
    (∫ t in E, ‖mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N t‖ ^ 2) ≤
      2816 * Real.exp 1 * (T / (N : ℝ) + 1) *
        ((∑ p ∈ P j, 1 / (p : ℝ) ^ 2) +
          (∑ p ∈ P j, 1 / (p : ℝ) ^ 2) ^ 2 + (δ - 1)) +
      2 * ∑ b ∈ B, (K.card : ℝ) * ∑ k ∈ K, (A k) ^ 2 *
        ((16 * Real.exp 10 *
          (T / (N : ℝ) + (2 : ℝ) ^ (mrtAmplificationOrder ⌈Y b⌉₊ (lower k) + 1) * ⌈Y b⌉₊) *
            ((mrtAmplificationOrder ⌈Y b⌉₊ (lower k)).factorial : ℝ) ^ 2) /
          (V b) ^ (2 * mrtAmplificationOrder ⌈Y b⌉₊ (lower k))) := by
  let C := mrtTypicalCoefficient (J.erase j) P F
  let Q : κ → ℝ → ℂ := fun k =>
    mrtExponentialPolynomial ((P j).filter (fun p => bin p = k))
      (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ))
  let G : ℝ → ℂ := fun t => ∑ k ∈ K, Q k t * mrtCofactorPolynomial (P j) C N (lower k) t
  let D := mrtDyadicPolynomial (mrtTypicalCoefficient J P F) N
  have hG : Continuous G := continuous_finsetSum K (fun k _ =>
    (mrtExponentialPolynomial_continuous _ _ _).mul
      (mrtCofactorPolynomial_continuous (P j) C N (lower k)))
  have hc := mrt_witnessed_cofactor_energy K Q A lower (P j) C
    (mrtTypicalCoefficient_oneBounded _ _ _ hFb) hN hlow B Pprev Y hY hprev hprevbin
    (fun _ => F) (fun b hb p hp => hFb p (hprev b hb p hp).pos) V hV hT hE hET
    (fun _ _ => mrtExponentialPolynomial_continuous _ _ _) hsmall hcover
  change (∫ t in E, ‖G t‖ ^ 2) ≤ _ at hc
  have herr := mrt_typical_general_prime_mean_square J P hP hdis hj
    (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  simp_rw [mrt_extracted_prime_bins K (P j) bin hbin lower N F
    (mrtTypicalCoefficient (J.erase j) P F)] at herr
  change (∫ t in -T..T, ‖D t - G t‖ ^ 2) ≤ _ at herr
  apply (mrt_restricted_energy_split D G
    (mrtExponentialPolynomial_continuous _ _ _) hG hT.le hET).trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
  convert hh using 1; ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszUnitEuler.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

noncomputable def halaszUnitReciprocal (F : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖mrtArithmetic (halaszUnitCorrection F) n‖ / (n : ℝ)

lemma halasz_unit_reciprocal_nonneg (F : ℕ → ℂ) (n : ℕ) :
    0 ≤ halaszUnitReciprocal F n := by unfold halaszUnitReciprocal; positivity

lemma halasz_unit_reciprocal_one (F : ℕ → ℂ) : halaszUnitReciprocal F 1 = 1 := by
  simp [halaszUnitReciprocal, halaszUnitCorrection, mrtArithmetic]

lemma halasz_unit_reciprocal_mul (F : ℕ → ℂ) {m n : ℕ} (hcop : m.Coprime n) :
    halaszUnitReciprocal F (m * n) = halaszUnitReciprocal F m * halaszUnitReciprocal F n := by
  have hh := mrtArithmetic_isMultiplicative (halaszUnitCorrection F)
    (fromPrimePowers_multiplicative _) (fromPrimePowers_one _)
  unfold halaszUnitReciprocal
  rw [hh.map_mul_of_coprime hcop, norm_mul, Nat.cast_mul, mul_div_mul_comm]

lemma halasz_unit_reciprocal_prime_pow (F : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    halaszUnitReciprocal F (p ^ k) =
      ‖halaszUnitCorrectionLocal F p k‖ * ((p : ℝ)⁻¹) ^ k := by
  unfold halaszUnitReciprocal
  rw [mrtArithmetic_apply_pos _ (pow_pos hp.pos k), halasz_unit_correction_prime_pow F hp,
    Nat.cast_pow, div_eq_mul_inv, inv_pow]

lemma halasz_unit_reciprocal_local_summable (F : ℕ → ℂ) (hF : OneBounded F)
    {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => halaszUnitReciprocal F (p ^ k)) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  apply Summable.of_nonneg_of_le (fun k => halasz_unit_reciprocal_nonneg F (p ^ k))
    (f := fun k => 2 * ((p : ℝ)⁻¹) ^ k)
  · intro k
    rw [halasz_unit_reciprocal_prime_pow F hp]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases k with _ | k
    · simp
    · exact halasz_unit_correction_local_bound F hF hp (Nat.succ_pos k)
  · exact (summable_geometric_of_lt_one (by positivity) hr).mul_left 2

lemma halasz_unit_reciprocal_local_bound (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) ≤
      Real.exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2) := by
  let r : ℝ := (p : ℝ)⁻¹
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hrhalf : r ≤ 1 / 2 := by simpa only [one_div] using inv_anti₀ (by norm_num) hp2
  have hr1 : r < 1 := by linarith
  have hs := halasz_unit_reciprocal_local_summable F hF hp
  have ht : (∑' k : ℕ, halaszUnitReciprocal F (p ^ (k + 2))) ≤
      2 * r ^ 2 * (1 - r)⁻¹ := by
    have hgeom := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * r ^ 2)
    rw [← tsum_geometric_of_lt_one hr0 hr1, ← tsum_mul_left]
    apply (hs.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum _ hgeom
    intro k
    change halaszUnitReciprocal F (p ^ (k + 2)) ≤ _
    rw [halasz_unit_reciprocal_prime_pow F hp]
    have hh := halasz_unit_correction_local_bound F hF hp (by omega : 0 < k + 2)
    calc
      _ ≤ 2 * r ^ (k + 2) := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by rw [pow_add]; ring
  have he : (∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) =
      1 + ‖1 - F p‖ / p + ∑' k : ℕ, halaszUnitReciprocal F (p ^ (k + 2)) := by
    have hh := (hs.sum_add_tsum_nat_add 2).symm
    simpa [sum_range_succ, halasz_unit_reciprocal_prime_pow F hp,
      halaszUnitCorrectionLocal, hF1, norm_sub_rev, div_eq_mul_inv] using hh
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1 - r)).mpr
    linarith
  have htail : 2 * r ^ 2 * (1 - r)⁻¹ ≤ 4 / (p : ℝ) ^ 2 := by
    calc
      _ ≤ 2 * r ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by dsimp [r]; simp only [inv_pow, div_eq_mul_inv]; ring
  calc
    _ ≤ 1 + ‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2 := by rw [he]; linarith
    _ ≤ _ := by
      have hh := Real.add_one_le_exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2)
      linarith

lemma halasz_unit_reciprocal_prefix_le_prod (F : ℕ → ℂ) (hF : OneBounded F) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ)) ≤
      ∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, halaszUnitReciprocal F (p ^ k) := by
  have hlocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖halaszUnitReciprocal F (p ^ k)‖) := by
    intro p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (halasz_unit_reciprocal_nonneg F _)] using
      halasz_unit_reciprocal_local_summable F hF hp
  obtain ⟨_, he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := halaszUnitReciprocal F) (halasz_unit_reciprocal_one F) (fun {_ _} h => halasz_unit_reciprocal_mul F h)
    hlocal (N + 1)
  have hi : HasSum ((Nat.smoothNumbers (N + 1)).indicator (halaszUnitReciprocal F))
      (∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) :=
    (hasSum_subtype_iff_indicator (f := halaszUnitReciprocal F)
      (s := Nat.smoothNumbers (N + 1))).mp he
  have hsum : (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ)) =
      ∑ n ∈ Icc 1 N, (Nat.smoothNumbers (N + 1)).indicator (halaszUnitReciprocal F) n := by
    apply sum_congr rfl
    intro n hn
    have hn' := mem_Icc.mp hn
    rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn'.1 (by omega))]
    unfold halaszUnitReciprocal
    rw [mrtArithmetic_apply_pos _ hn'.1]
  rw [hsum]
  have hfirst := hi.summable.sum_le_tsum (Icc 1 N)
    (fun n _ => Set.indicator_nonneg (fun n _ => halasz_unit_reciprocal_nonneg F n) n)
  rw [hi.tsum_eq] at hfirst
  exact hfirst

lemma halasz_unit_reciprocal_prod_bound (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∏ p ∈ primesUpTo N, ∑' k : ℕ, halaszUnitReciprocal F (p ^ k)) ≤
      Real.exp (halaszPrimeDiscrepancy F 0 N + 8) := by
  calc
    _ ≤ ∏ p ∈ primesUpTo N, Real.exp (‖1 - F p‖ / p + 4 / (p : ℝ) ^ 2) := by
      apply prod_le_prod₀
      · intro p _
        exact tsum_nonneg (fun _ => halasz_unit_reciprocal_nonneg F _)
      · intro p hp
        exact halasz_unit_reciprocal_local_bound F hF hF1 (mem_filter.mp hp).2
    _ = Real.exp ((∑ p ∈ primesUpTo N, ‖1 - F p‖ / p) +
        4 * ∑ p ∈ primesUpTo N, 1 / (p : ℝ) ^ 2) := by
      rw [← Real.exp_sum, sum_add_distrib, mul_sum]
      congr 2
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp ((∑ p ∈ primesUpTo N, ‖1 - F p‖ / p) + 8) := by
      apply Real.exp_le_exp.mpr
      linarith [mrt_prime_inverse_square_sum N]
    _ = _ := by simp [halaszPrimeDiscrepancy, mrtArchimedeanTwist]

theorem halasz_unit_correction_reciprocal (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ)) ≤
      Real.exp (halaszPrimeDiscrepancy F 0 N + 8) :=
  (halasz_unit_reciprocal_prefix_le_prod F hF N).trans
    (halasz_unit_reciprocal_prod_bound F hF hF1 N)

lemma halasz_twisted_prime_discrepancy (F : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    halaszPrimeDiscrepancy (halaszTwistedFunction F t) 0 N =
      halaszPrimeDiscrepancy F t N := by
  simp [halaszPrimeDiscrepancy, halaszTwistedFunction, mrtArchimedeanTwist]

theorem halasz_twisted_unit_reciprocal (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection (halaszTwistedFunction F t) n‖ / (n : ℝ)) ≤
      Real.exp (halaszPrimeDiscrepancy F t N + 8) := by
  simpa only [halasz_twisted_prime_discrepancy] using
    halasz_unit_correction_reciprocal (halaszTwistedFunction F t)
      (halasz_twisted_oneBounded F hF t) (halasz_twisted_one F hF1 t) N


theorem halasz_near_correction_reciprocal :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      (∑ n ∈ Icc 1 N,
        ‖halaszUnitCorrection (halaszTwistedFunction (mrtMissingCoefficient F Q) t) n‖ / (n : ℝ)) ≤
          Real.exp 8 * (Real.log N) ^ (7 / (8 : ℝ)) := by
  filter_upwards [halasz_near_masked_discrepancy, Filter.eventually_ge_atTop 2]
    with N hN hN2
  intro F hF1 hF Q hQ hcut t hD
  have hrec := halasz_twisted_unit_reciprocal (mrtMissingCoefficient F Q)
    (mrtMissingCoefficient_oneBounded F hF Q) (mrtMissingCoefficient_one F hF1 Q hQ) t N
  have hdis := hN F hF Q hQ hcut t hD
  apply hrec.trans
  calc
    _ ≤ Real.exp (7 / 8 * Real.log (Real.log N) + 8) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      rw [Real.rpow_def_of_pos hl, ← Real.exp_add]
      congr 1
      ring

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszUnitMean.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset
open scoped Classical

lemma halasz_real_hyperbola (G : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, G p.1 p.2) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), G d m := by
  have hh := (halasz_sum_divisorsAntidiagonal (fun d m => (G d m : ℂ)) N).trans
    (halasz_hyperbola_rows (fun d m => (G d m : ℂ)) N)
  exact_mod_cast hh

lemma halasz_unit_logarithmic_sum (F : ℕ → ℂ) (hF : OneBounded F) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ * Real.log n) ≤
      halaszPrimePowerLogConstant * N *
        ∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ) := by
  have hC : 0 ≤ halaszPrimePowerLogConstant := by
    unfold halaszPrimePowerLogConstant
    positivity
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors,
        halaszPrimePowerLog d * ‖halaszUnitCorrection F (n / d)‖ :=
      sum_le_sum (fun n _ => halasz_unit_correction_log_bound F hF n)
    _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
        halaszPrimePowerLog m * ‖halaszUnitCorrection F d‖ := by
      calc
        _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
            halaszPrimePowerLog p.2 * ‖halaszUnitCorrection F p.1‖ := by
          apply sum_congr rfl
          intro n _
          exact (Nat.sum_divisorsAntidiagonal' (fun d m =>
            halaszPrimePowerLog m * ‖halaszUnitCorrection F d‖)).symm
        _ = _ := halasz_real_hyperbola (fun d m => halaszPrimePowerLog m * ‖halaszUnitCorrection F d‖) N
    _ ≤ ∑ d ∈ Icc 1 N, (halaszPrimePowerLogConstant * N) *
        (‖halaszUnitCorrection F d‖ / (d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hq : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd0).mpr (by simpa using (mem_Icc.mp hd).2)
      rw [← sum_mul]
      calc
        _ ≤ (halaszPrimePowerLogConstant * (N / d : ℕ)) * ‖halaszUnitCorrection F d‖ :=
          mul_le_mul_of_nonneg_right (halasz_prime_power_log_sum (N / d) hq) (norm_nonneg _)
        _ ≤ (halaszPrimePowerLogConstant * ((N : ℝ) / d)) * ‖halaszUnitCorrection F d‖ := by
          gcongr
          exact Nat.cast_div_le
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm

lemma halasz_positive_log_to_mean (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.log N * (∑ n ∈ Icc 1 N, g n) ≤
      (∑ n ∈ Icc 1 N, g n * Real.log n) +
        (N : ℝ) * ∑ n ∈ Icc 1 N, g n / n := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_sub_one_of_pos (div_pos hN0 hn0)
  rw [Real.log_div hN0.ne' hn0.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh (hg n)
  have he : (N : ℝ) * (g n / n) = g n * ((N : ℝ) / n) := by ring
  rw [he]
  nlinarith [hg n]

theorem halasz_unit_correction_mean (F : ℕ → ℂ) (hF : OneBounded F)
    (hF1 : F 1 = 1) (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖) ≤
      (halaszPrimePowerLogConstant + 1) * N / Real.log N *
        Real.exp (halaszPrimeDiscrepancy F 0 N + 8) := by
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ halaszPrimePowerLogConstant + 1 := by
    unfold halaszPrimePowerLogConstant
    positivity
  have hh := halasz_positive_log_to_mean (fun n => ‖halaszUnitCorrection F n‖)
    (fun _ => norm_nonneg _) N (by omega)
  have hw := halasz_unit_logarithmic_sum F hF N
  have he := halasz_unit_correction_reciprocal F hF hF1 N
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (halaszPrimePowerLogConstant + 1) * (N : ℝ) by positivity)
  calc
    _ ≤ (halaszPrimePowerLogConstant + 1) * N *
        ∑ n ∈ Icc 1 N, ‖halaszUnitCorrection F n‖ / (n : ℝ) := by nlinarith
    _ ≤ (halaszPrimePowerLogConstant + 1) * N *
        Real.exp (halaszPrimeDiscrepancy F 0 N + 8) := hmul
    _ = _ := by ring


theorem halasz_near_correction_mean :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      (∑ n ∈ Icc 1 N,
        ‖halaszUnitCorrection (halaszTwistedFunction (mrtMissingCoefficient F Q) t) n‖) ≤
          ((halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
            (Real.log N) ^ (-1 / (8 : ℝ)) := by
  filter_upwards [halasz_near_masked_discrepancy, Filter.eventually_ge_atTop 2]
    with N hN hN2
  intro F hF1 hF Q hQ hcut t hD
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC : 0 ≤ halaszPrimePowerLogConstant + 1 := by
    unfold halaszPrimePowerLogConstant
    positivity
  have hmean := halasz_unit_correction_mean (halaszTwistedFunction (mrtMissingCoefficient F Q) t)
    (halasz_twisted_oneBounded _ (mrtMissingCoefficient_oneBounded F hF Q) t)
    (halasz_twisted_one _ (mrtMissingCoefficient_one F hF1 Q hQ) t) N hN2
  rw [halasz_twisted_prime_discrepancy] at hmean
  apply hmean.trans
  have hdis := hN F hF Q hQ hcut t hD
  have he : Real.exp (7 / 8 * Real.log (Real.log N) + 8) =
      Real.exp 8 * (Real.log N) ^ (7 / (8 : ℝ)) := by
    rw [Real.rpow_def_of_pos hl, ← Real.exp_add]
    congr 1
    ring
  have hp : (Real.log N) ^ (7 / (8 : ℝ)) / Real.log N =
      (Real.log N) ^ (-1 / (8 : ℝ)) := by
    calc
      _ = (Real.log N) ^ (7 / (8 : ℝ)) / (Real.log N) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (Real.log N) ^ (7 / (8 : ℝ) - 1) := (Real.rpow_sub hl _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ (halaszPrimePowerLogConstant + 1) * N / Real.log N *
        Real.exp (7 / 8 * Real.log (Real.log N) + 8) := by gcongr
    _ = ((halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        ((Real.log N) ^ (7 / (8 : ℝ)) / Real.log N) := by rw [he]; ring
    _ = _ := by rw [hp]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszUnitRenormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

noncomputable def halaszPhaseMean (F : ℕ → ℂ) (t : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 N, F n * halaszPowerPhase t n

noncomputable def halaszUnitMain (F : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ) * ∑ d ∈ Icc 1 N, halaszUnitCorrection F d / (d : ℂ)

lemma halasz_power_phase_mul (t x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    halaszPowerPhase t (x * y) = halaszPowerPhase t x * halaszPowerPhase t y := by
  simp only [halaszPowerPhase, Real.log_mul hx.ne' hy.ne', mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]

lemma halasz_phase_factor_norm (t x : ℝ) :
    ‖halaszPowerPhase t x / (1 + (-t : ℂ) * Complex.I)‖ ≤ 1 := by
  have hd : 1 ≤ ‖(1 : ℂ) + (-t : ℂ) * Complex.I‖ := by
    simpa [Complex.mul_re] using Complex.re_le_norm ((1 : ℂ) + (-t : ℂ) * Complex.I)
  rw [norm_div, halasz_power_phase_norm]
  exact (div_le_one (by linarith)).mpr hd

lemma halasz_phase_mean_hyperbola (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    halaszPhaseMean F t N = ∑ d ∈ Icc 1 N,
      halaszUnitCorrection F d * halaszPowerPhase t d *
        ∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m := by
  unfold halaszPhaseMean
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
        halaszUnitCorrection F p.1 * halaszPowerPhase t (p.1 * p.2) := by
      apply sum_congr rfl
      intro n hn
      rw [halasz_unit_correction_divisor_sum F hF hF1 (mem_Icc.mp hn).1, sum_mul,
        Nat.sum_divisorsAntidiagonal (fun a b =>
          halaszUnitCorrection F a * halaszPowerPhase t (a * b))]
      apply sum_congr rfl
      intro d hd
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ = ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d),
        halaszUnitCorrection F d * halaszPowerPhase t (d * m) :=
      (halasz_sum_divisorsAntidiagonal (fun d m =>
        halaszUnitCorrection F d * halaszPowerPhase t (d * m)) N).trans
          (halasz_hyperbola_rows (fun d m =>
            halaszUnitCorrection F d * halaszPowerPhase t (d * m)) N)
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [halasz_power_phase_mul t d m
        (by exact_mod_cast (mem_Icc.mp hd).1) (by exact_mod_cast (mem_Icc.mp hm).1)]
      ring

lemma halasz_phase_main_local (t : ℝ) (N d : ℕ) (hd : 0 < d) :
    halaszPowerPhase t d *
      (((N : ℝ) / d : ℝ) * halaszPowerPhase t ((N : ℝ) / d) /
        (1 + (-t : ℂ) * Complex.I)) =
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * (N : ℂ) / d := by
  by_cases hN : N = 0
  · subst N; simp
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have he := halasz_power_phase_mul t d ((N : ℝ) / d) hdp (div_pos hNp hdp)
  rw [mul_div_cancel₀ _ hdp.ne'] at he
  push_cast
  rw [he]
  ring

theorem halasz_phase_mean_main_error (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N‖ ≤
      9 * (1 + |t|) * ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := by
  have he : halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N =
      ∑ d ∈ Icc 1 N, halaszUnitCorrection F d * halaszPowerPhase t d *
        ((∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m) -
          (((N : ℝ) / d : ℝ) * halaszPowerPhase t ((N : ℝ) / d) /
            (1 + (-t : ℂ) * Complex.I))) := by
    rw [halasz_phase_mean_hyperbola F hF hF1, halaszUnitMain, ← mul_assoc, mul_sum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hh := halasz_phase_main_local t N d (mem_Icc.mp hd).1
    calc
      _ = halaszUnitCorrection F d * halaszPowerPhase t d *
          (∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m) -
          halaszUnitCorrection F d *
            ((halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * (N : ℂ) / d) := by ring
      _ = _ := by rw [← hh]; ring
  rw [he]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d * halaszPowerPhase t d *
        ((∑ m ∈ Icc 1 (N / d), halaszPowerPhase t m) -
          (((N : ℝ) / d : ℝ) * halaszPowerPhase t ((N : ℝ) / d) /
            (1 + (-t : ℂ) * Complex.I)))‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ * (9 * (1 + |t|)) := by
      apply sum_le_sum
      intro d hd
      have hh := halasz_power_phase_sum_real t ((N : ℝ) / d) (by positivity)
      rw [Nat.floor_div_natCast, Nat.floor_natCast] at hh
      simpa only [norm_mul, halasz_power_phase_norm, mul_one] using
        mul_le_mul_of_nonneg_left hh (norm_nonneg (halaszUnitCorrection F d))
    _ = _ := by rw [← sum_mul]; ring


theorem halasz_unit_renormalization (F : ℕ → ℂ) (hF : Multiplicative F)
    (hF1 : F 1 = 1) (t : ℝ) (N : ℕ) :
    ‖halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszPhaseMean F 0 N‖ ≤
      18 * (1 + |t|) * ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := by
  have hzero : halaszPowerPhase 0 N / (1 + (-(0 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp [halaszPowerPhase]
  have h0 := halasz_phase_mean_main_error F hF hF1 0 N
  rw [hzero, one_mul] at h0
  norm_num at h0
  have ht := halasz_phase_mean_main_error F hF hF1 t N
  have he : halaszPhaseMean F t N -
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszPhaseMean F 0 N =
      (halaszPhaseMean F t N -
        (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) * halaszUnitMain F N) +
      (halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) *
        (halaszUnitMain F N - halaszPhaseMean F 0 N) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hh : ‖(halaszPowerPhase t N / (1 + (-t : ℂ) * Complex.I)) *
        (halaszUnitMain F N - halaszPhaseMean F 0 N)‖ ≤
      9 * ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := by
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (halasz_phase_factor_norm t N) (norm_nonneg _)).trans
      (by simpa using h0)
  have hmass : 0 ≤ ∑ d ∈ Icc 1 N, ‖halaszUnitCorrection F d‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  nlinarith [abs_nonneg t]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/HalaszNearRenormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset Filter


theorem halasz_near_renormalization :
    ∀ᶠ N : ℕ in atTop, ∀ (F : ℕ → ℂ), F 1 = 1 → Multiplicative F → OneBounded F →
      ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, (p : ℝ) ≤ Real.exp (Real.sqrt (Real.log N))) →
      ∀ t : ℝ, squaredDistance F (mrtArchimedeanTwist t) N ≤
        Real.log (Real.log N) / 8 →
      ∀ u : ℝ, |u| ≤ (Real.log N) ^ (1 / (16 : ℝ)) →
      let G := halaszTwistedFunction (mrtMissingCoefficient F Q) t
      ‖halaszPhaseMean G u N -
        (halaszPowerPhase u N / (1 + (-u : ℂ) * Complex.I)) * halaszPhaseMean G 0 N‖ ≤
      (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        (Real.log N) ^ (-1 / (16 : ℝ)) := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [halasz_near_correction_mean, hlog] with N hmean hlogN
  intro F hF1 hFm hFb Q hQ hcut t hD u hu
  dsimp only
  let G := halaszTwistedFunction (mrtMissingCoefficient F Q) t
  have hGm : Multiplicative G := halasz_twisted_multiplicative _
    (mrtMissingCoefficient_multiplicative F hFm Q hQ) t
  have hG1 : G 1 = 1 := halasz_twisted_one _ (mrtMissingCoefficient_one F hF1 Q hQ) t
  have hh := halasz_unit_renormalization G hGm hG1 u N
  have hm := hmean F hF1 hFb Q hQ hcut t hD
  have hl : 0 < Real.log (N : ℝ) := by linarith
  have hp : 1 ≤ (Real.log N) ^ (1 / (16 : ℝ)) := Real.one_le_rpow hlogN (by norm_num)
  have hb : 18 * (1 + |u|) ≤ 36 * (Real.log N) ^ (1 / (16 : ℝ)) := by linarith
  have hc : 0 ≤ (halaszPrimePowerLogConstant + 1) * Real.exp 8 := by
    unfold halaszPrimePowerLogConstant
    positivity
  have he : (Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ)) =
      (Real.log N) ^ (-1 / (16 : ℝ)) := by
    rw [← Real.rpow_add hl]
    norm_num
  apply hh.trans
  calc
    _ ≤ (36 * (Real.log N) ^ (1 / (16 : ℝ))) *
        (((halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
          (Real.log N) ^ (-1 / (8 : ℝ))) := by
      exact mul_le_mul hb hm (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = (36 * (halaszPrimePowerLogConstant + 1) * Real.exp 8) * N *
        ((Real.log N) ^ (1 / (16 : ℝ)) * (Real.log N) ^ (-1 / (8 : ℝ))) := by ring
    _ = _ := by rw [he]

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTBandPowerSaving.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

lemma mrt_log_later_band_lower (P Q : ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q) :
    (k : ℝ) ^ 8 * Real.log Q * Real.log P ≤
      Real.log (mrtBandLower P Q k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ (4 * k) :=
    pow_le_pow_right₀ hk1 (by omega)
  have hq : Real.log Q ≤ Real.log Q ^ (k - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ k - 1 by omega)
  simp only [mrtBandLower, Real.log_exp]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hpow hq (by linarith) (by positivity)) hP

theorem mrt_later_band_exponential_budget {η P Q : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (hk : 2 ≤ k) (hP : 0 ≤ Real.log P) (hQ : 1 ≤ Real.log Q)
    (hbudget : 8192 ≤ η * Real.log Q) :
    2048 * (k : ℝ) ^ 6 * Real.log P ≤
      η * Real.log (mrtBandLower P Q k) / (4 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 := mul_le_mul_of_nonneg_left (mrt_log_later_band_lower P Q k hk hP hQ) hη
  have h2 := mul_le_mul_of_nonneg_left hbudget
    (show 0 ≤ (k : ℝ) ^ 8 * Real.log P by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ) ^ 2)).mpr
  have he : (2048 * (k : ℝ) ^ 6 * Real.log P) * (4 * (k : ℝ) ^ 2) =
      8192 * (k : ℝ) ^ 8 * Real.log P := by ring
  rw [he]
  nlinarith

end TwoPointCorrelations

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/TwoPointCorrelations/MRTResolution.lean
Apache License 2.0.
-/

namespace OAI


namespace TwoPointCorrelations

open Finset

noncomputable def mrtBaseResolution (P Q η : ℝ) : ℝ :=
  Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))

noncomputable def mrtResolution (P Q η : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * mrtBaseResolution P Q η

lemma mrtBaseResolution_pos (P Q η : ℝ) : 0 < mrtBaseResolution P Q η :=
  Real.exp_pos _

lemma mrtResolution_one (P Q η : ℝ) : mrtResolution P Q η 1 = mrtBaseResolution P Q η := by
  simp [mrtResolution]

lemma mrtResolution_pos (P Q η : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    0 < mrtResolution P Q η j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  exact mul_pos (sq_pos_of_pos hj0) (mrtBaseResolution_pos P Q η)

lemma mrt_base_resolution_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) : mrtBaseResolution P Q η ≤ P := by
  have hp0 : 0 < P := by linarith
  have hlp := Real.log_nonneg hP
  have hlq := Real.log_nonneg hQ
  have he : (1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q) ≤
      Real.log P := by nlinarith [mul_nonneg hη hlp]
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hp0)

lemma mrt_resolution_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) :
    mrtResolution P Q η j ≤ (j : ℝ) ^ 2 * P :=
  mul_le_mul_of_nonneg_left (mrt_base_resolution_le hP hQ hη) (sq_nonneg _)

lemma mrt_resolution_log_le {P Q η : ℝ} (hP : 1 ≤ P)
    (hQ : 1 ≤ Real.log Q) (hη : 0 ≤ η) (j : ℕ) (hj : 1 ≤ j) :
    Real.log (mrtResolution P Q η j) ≤ 2 * Real.log (j : ℝ) + Real.log P := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hh := Real.log_le_log (mrtResolution_pos P Q η hj)
    (mrt_resolution_le hP hQ hη j)
  rwa [Real.log_mul (pow_ne_zero _ hj0.ne') (by linarith : P ≠ 0),
    Real.log_pow, Nat.cast_ofNat] at hh

lemma mrt_base_resolution_balance (P Q η : ℝ) (hQ : 1 < Q) :
    mrtBaseResolution P Q η ^ 3 * Real.log Q *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) = 1 := by
  have hq : 0 < Real.log Q := Real.log_pos hQ
  unfold mrtBaseResolution
  rw [← Real.exp_nat_mul]
  have he : (3 : ℝ) * ((1 / 6 - η) * Real.log P -
      (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
      (-2 * mrtFrequencyExponent η 0 * Real.log P) = 0 := by
    rw [mrtFrequencyExponent_zero]
    ring
  calc
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q))) * Real.exp (Real.log (Real.log Q)) *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) := by
      rw [Real.exp_log hq]
      norm_num
    _ = Real.exp (3 * ((1 / 6 - η) * Real.log P -
          (1 / 3) * Real.log (Real.log Q)) + Real.log (Real.log Q) +
          (-2 * mrtFrequencyExponent η 0 * Real.log P)) := by
      rw [Real.exp_add, Real.exp_add]
    _ = 1 := by rw [he, Real.exp_zero]

lemma mrt_base_resolution_first_cost (P Q η : ℝ) (hQ : 1 < Q) :
    mrtBaseResolution P Q η ^ 2 * Real.log Q *
        Real.exp (-2 * mrtFrequencyExponent η 0 * Real.log P) =
      (mrtBaseResolution P Q η)⁻¹ := by
  have hh := mrt_base_resolution_balance P Q η hQ
  have hH := mrtBaseResolution_pos P Q η
  rw [← one_div]
  apply (eq_div_iff hH.ne').mpr
  convert hh using 1
  ring

lemma mrt_resolution_inverse_sum (P Q η : ℝ) (J : ℕ) :
    (∑ j ∈ Icc 1 J, (mrtResolution P Q η j)⁻¹) ≤
      2 * (mrtBaseResolution P Q η)⁻¹ := by
  have hs : (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have he : Icc 1 J = Ioo 0 (J + 1) := by ext j; simp; omega
    rw [he]
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
  calc
    _ = (∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹) * (mrtBaseResolution P Q η)⁻¹ := by
      simp only [mrtResolution, mul_inv_rev, sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr (mrtBaseResolution_pos P Q η).le)

end TwoPointCorrelations

end OAI

end
