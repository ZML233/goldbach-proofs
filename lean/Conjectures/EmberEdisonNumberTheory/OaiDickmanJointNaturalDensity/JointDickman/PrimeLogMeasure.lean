import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SelectedPrimeOdds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Mathlib.Algebra.Order.Floor.Semifield
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.PrimeSetWeights
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Mathlib.Data.ZMod.Basic
import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanBrunUpperSieve.JointDickman.Arithmetic.RequiredPrimeSubset
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.JointDickman.Arithmetic.MertensDischarge
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothCorrectionSeries.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def smoothDirichletTerm (E : Finset ℕ) (z s : ℝ) (n : ℕ) : ℝ :=
  smoothCorrection E z n / (n : ℝ) ^ s

@[simp] theorem smoothDirichletTerm_one (E : Finset ℕ) (z s : ℝ) :
    smoothDirichletTerm E z s 1 = 1 := by
  simp [smoothDirichletTerm]

theorem smoothDirichletTerm_mul (E : Finset ℕ) (z s : ℝ) {m n : ℕ}
    (hmn : m.Coprime n) :
    smoothDirichletTerm E z s (m * n) =
      smoothDirichletTerm E z s m * smoothDirichletTerm E z s n := by
  simp only [smoothDirichletTerm, (smoothCorrection_isMultiplicative E z).map_mul_of_coprime hmn,
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem smoothDirichletTerm_prime_pow (E : Finset ℕ) (z s : ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    smoothDirichletTerm E z s (p ^ k) =
      (if p ∈ E then -z / (p : ℝ) ^ s else 0) ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  simp only [smoothDirichletTerm, smoothCorrection_prime_pow E z hp hk, Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm (k : ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow, hk]

theorem smoothDirichletTerm_ratio_lt_one (E : Finset ℕ) {z s : ℝ}
    (hz : |z| < 1) (hs : 0 ≤ s) {p : ℕ} (hp : p.Prime) :
    ‖(if p ∈ E then -z / (p : ℝ) ^ s else 0)‖ < 1 := by
  by_cases hpE : p ∈ E
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ s := Real.one_le_rpow hp1 hs
    simp only [hpE, ite_eq_left, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hp0 s)]
    exact (div_lt_one (Real.rpow_pos_of_pos hp0 s)).mpr (hz.trans_le hpow)
  · simp [hpE]

theorem smoothDirichletTerm_support (E : Finset ℕ) (z s : ℝ) :
    Function.support (smoothDirichletTerm E z s) ⊆ Nat.factoredNumbers E := by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp [smoothDirichletTerm] at hn
  refine ⟨hn0, ?_⟩
  by_contra h
  simp [smoothDirichletTerm, smoothCorrection, hn0, h] at hn

theorem smoothCorrection_hasSum (E : Finset ℕ) {z s : ℝ}
    (hz : |z| < 1) (hs : 0 ≤ s) :
    Summable (fun n => ‖smoothDirichletTerm E z s n‖) ∧
      HasSum (smoothDirichletTerm E z s)
        (∏ p ∈ E with p.Prime, (1 + z / (p : ℝ) ^ s)⁻¹) := by
  have hlocal : ∀ {p : ℕ}, p.Prime →
      Summable (fun k => ‖smoothDirichletTerm E z s (p ^ k)‖) := by
    intro p hp
    simp_rw [smoothDirichletTerm_prime_pow E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (smoothDirichletTerm_ratio_lt_one E hz hs hp)
  obtain ⟨hnorm, hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (smoothDirichletTerm_one E z s) (smoothDirichletTerm_mul E z s) hlocal E
  have hsupport := smoothDirichletTerm_support E z s
  have habs_support : Function.support (fun n => ‖smoothDirichletTerm E z s n‖) ⊆
      Nat.factoredNumbers E := by
    intro n hn
    apply hsupport
    simpa only [Function.mem_support, norm_ne_zero_iff] using hn
  refine ⟨((hasSum_subtype_iff_of_support_subset habs_support).mp hnorm.hasSum).summable, ?_⟩
  apply (hasSum_subtype_iff_of_support_subset hsupport).mp
  convert hsum using 1
  · rfl
  apply prod_congr rfl
  intro p hp
  obtain ⟨_, hprime⟩ := mem_filter.mp hp
  simp_rw [smoothDirichletTerm_prime_pow E z s hprime]
  rw [(hasSum_geometric_of_norm_lt_one
    (smoothDirichletTerm_ratio_lt_one E hz hs hprime)).tsum_eq]
  simp [mem_of_mem_filter p hp, sub_eq_add_neg, neg_div]

theorem smoothCorrection_zeroth_moment (E : Finset ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => smoothCorrection E z n / (n : ℝ))
      (∏ p ∈ E with p.Prime, (1 + z / (p : ℝ))⁻¹) := by
  have h := (smoothCorrection_hasSum E hz (by norm_num : (0 : ℝ) ≤ 1)).2
  have hf : smoothDirichletTerm E z 1 = fun n => smoothCorrection E z n / (n : ℝ) := by
    funext n
    simp [smoothDirichletTerm]
  rw [hf] at h
  simpa using h

theorem smoothDirichletTerm_abs (E : Finset ℕ) {z : ℝ} (hz : 0 ≤ z)
    (s : ℝ) (n : ℕ) :
    |smoothDirichletTerm E z s n| = smoothDirichletTerm E (-z) s n := by
  simp only [smoothDirichletTerm, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    smoothCorrection, ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow, abs_neg, abs_of_nonneg hz]

theorem smoothCorrection_abs_hasSum (E : Finset ℕ) {z s : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hs : 0 ≤ s) :
    HasSum (fun n => |smoothCorrection E z n| / (n : ℝ) ^ s)
      (∏ p ∈ E with p.Prime, (1 - z / (p : ℝ) ^ s)⁻¹) := by
  have hz' : |-z| < 1 := by simpa [abs_of_nonneg hz] using hz1
  have h := (smoothCorrection_hasSum E hz' hs).2
  have hf : smoothDirichletTerm E (-z) s =
      fun n => |smoothCorrection E z n| / (n : ℝ) ^ s := by
    funext n
    rw [← smoothDirichletTerm_abs E hz]
    simp [smoothDirichletTerm, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div, sub_eq_add_neg] using h

theorem smoothCorrection_abs_sum_le_exp (E S : Finset ℕ) {z s : ℝ}
    (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (hs : 0 ≤ s) :
    (∑ n ∈ S, |smoothCorrection E z n| / (n : ℝ) ^ s) ≤
      Real.exp (2 * z * ∑ p ∈ E with p.Prime, 1 / (p : ℝ) ^ s) := by
  have hsum := smoothCorrection_abs_hasSum E hz (by linarith) hs
  calc
    _ ≤ ∏ p ∈ E with p.Prime, (1 - z / (p : ℝ) ^ s)⁻¹ := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _ ≤ Real.exp (2 * ∑ p ∈ E with p.Prime, z / (p : ℝ) ^ s) := by
      apply inverse_product_le_exp
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have hpow := Real.one_le_rpow hp1 hs
      refine ⟨div_nonneg hz (by positivity), ?_⟩
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    _ = _ := by
      congr 1
      simp only [div_eq_mul_inv, one_mul, ← mul_sum]
      ring

theorem roughConvolutionTail_le_exp (E : Finset ℕ) {z ε : ℝ}
    (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (N V : ℕ) (hV : 0 < V) :
    |roughConvolutionTail E z N V| ≤
      ((N : ℝ) / (V : ℝ) ^ ε) *
        Real.exp (2 * z * ∑ p ∈ E with p.Prime, 1 / (p : ℝ) ^ (1 - ε)) := by
  calc
    _ ≤ ((N : ℝ) / (V : ℝ) ^ ε) *
        ∑ v ∈ Ioc V N, |smoothCorrection E z v| / (v : ℝ) ^ (1 - ε) :=
      roughConvolutionTail_rankin E hz (by linarith) hε N V hV
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (smoothCorrection_abs_sum_le_exp E (Ioc V N) hz hzhalf (by linarith))
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughMomentBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem shifted_reciprocal_le {p P : ℝ} (hp : 0 < p) (hpP : p ≤ P)
    (hlog : 0 < Real.log P) :
    1 / p ^ (1 - 1 / Real.log P) ≤ Real.exp 1 / p := by
  have hpow : p ^ (1 / Real.log P) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle : Real.log p ≤ Real.log P := Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp, Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le

theorem shifted_prime_sum_le (P : ℕ) (hlog : 0 < Real.log P) :
    (∑ p ∈ Nat.primesLE P, 1 / (p : ℝ) ^ (1 - 1 / Real.log P)) ≤
      Real.exp 1 * primeReciprocalSum P := by
  simp only [primeReciprocalSum, Nat.floor_natCast, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP, hprime⟩ := Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using shifted_reciprocal_le
    (by exact_mod_cast hprime.pos) (by exact_mod_cast hpP) hlog


theorem smoothCorrection_shifted_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : ℕ) (S : Finset ℕ) (z : ℝ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1 / 2 →
      (∑ n ∈ S, |smoothCorrection (Nat.primesLE P) z n| /
        (n : ℝ) ^ (1 - 1 / Real.log P)) ≤
        A * (Real.log P) ^ (Real.exp 1) := by
  obtain ⟨M, C, hC, hbound⟩ := hM
  refine ⟨Real.exp (Real.exp 1 * (|M| + C)), Real.exp_pos _, ?_⟩
  intro P S z hP hlog hz hzhalf
  have hlogpos : 0 < Real.log P := by linarith
  have hshift : 0 ≤ 1 - 1 / Real.log P := by
    have h := (div_le_one hlogpos).mpr hlog
    linarith
  have hMertens : primeReciprocalSum P ≤ Real.log (Real.log P) + |M| + C := by
    have h := (abs_le.mp (hbound P (by exact_mod_cast hP))).2
    have hCdiv : C / Real.log P ≤ C := (div_le_iff₀ hlogpos).mpr (by nlinarith)
    have hMabs := le_abs_self M
    simp only [← primesLE_eq_filter] at h
    change primeReciprocalSum P - Real.log (Real.log P) - M ≤ C / Real.log P at h
    linarith
  have hprime : (Nat.primesLE P).filter Nat.Prime = Nat.primesLE P :=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _ ≤ Real.exp (2 * z * ∑ p ∈ Nat.primesLE P,
        1 / (p : ℝ) ^ (1 - 1 / Real.log P)) := by
      simpa only [hprime] using smoothCorrection_abs_sum_le_exp
        (Nat.primesLE P) S hz hzhalf hshift
    _ ≤ Real.exp (∑ p ∈ Nat.primesLE P, 1 / (p : ℝ) ^ (1 - 1 / Real.log P)) := by
      apply Real.exp_le_exp.mpr
      have hsum : 0 ≤ ∑ p ∈ Nat.primesLE P, 1 / (p : ℝ) ^ (1 - 1 / Real.log P) :=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _ ≤ Real.exp (Real.exp 1 * primeReciprocalSum P) :=
      Real.exp_le_exp.mpr (shifted_prime_sum_le P hlogpos)
    _ ≤ Real.exp (Real.exp 1 * (Real.log (Real.log P) + |M| + C)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMertens (Real.exp_pos _).le)
    _ = _ := by
      rw [show Real.exp 1 * (Real.log (Real.log P) + |M| + C) =
        Real.exp 1 * (|M| + C) + Real.log (Real.log P) * Real.exp 1 by ring,
        Real.exp_add, ← Real.rpow_def_of_pos hlogpos]

theorem roughConvolutionTail_shifted_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P N V : ℕ) (z : ℝ),
      2 ≤ P → 1 ≤ Real.log P → 0 < V → 0 ≤ z → z ≤ 1 / 2 →
      |roughConvolutionTail (Nat.primesLE P) z N V| ≤
        (N : ℝ) / (V : ℝ) ^ (1 / Real.log P) *
          (A * (Real.log P) ^ (Real.exp 1)) := by
  obtain ⟨A, hA, hmoment⟩ := smoothCorrection_shifted_bound hM
  refine ⟨A, hA, fun P N V z hP hlog hV hz hzhalf => ?_⟩
  have hlogpos : 0 < Real.log P := by linarith
  exact (roughConvolutionTail_rankin (Nat.primesLE P) hz (by linarith)
    (by positivity) N V hV).trans
      (mul_le_mul_of_nonneg_left (hmoment P (Ioc V N) z hP hlog hz hzhalf)
        (by positivity))

theorem log_pow_le_rpow (k : ℕ) {v ε : ℝ} (hv : 1 ≤ v) (hε : 0 < ε) :
    (Real.log v) ^ k ≤ ((k.factorial : ℝ) / ε ^ k) * v ^ ε := by
  have hv0 : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hfact : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h := (div_le_iff₀ hfact).mp
    (Real.pow_div_factorial_le_exp (ε * Real.log v) (mul_nonneg hε.le (Real.log_nonneg hv)) k)
  have hexp : Real.exp (ε * Real.log v) = v ^ ε := by
    rw [Real.rpow_def_of_pos hv0, mul_comm]
  rw [mul_pow, hexp] at h
  calc
    (Real.log v) ^ k ≤ (v ^ ε * (k.factorial : ℝ)) / ε ^ k :=
      (le_div_iff₀ (pow_pos hε k)).mpr (by nlinarith [h])
    _ = _ := by ring

theorem smoothCorrection_log_moment_le (E S : Finset ℕ) (k : ℕ)
    (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∑ n ∈ S, |smoothCorrection E z n| / (n : ℝ) * (Real.log n) ^ k) ≤
      ((k.factorial : ℝ) / ε ^ k) *
        ∑ n ∈ S, |smoothCorrection E z n| / (n : ℝ) ^ (1 - ε) := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _ ≤ (|smoothCorrection E z n| / (n : ℝ)) *
        (((k.factorial : ℝ) / ε ^ k) * (n : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left (log_pow_le_rpow k hn1 hε) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hnpos, Real.rpow_one]
      field_simp


theorem smoothCorrection_log_moments_bound
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : ℕ) (S : Finset ℕ) (z : ℝ) (k : ℕ),
      2 ≤ P → 1 ≤ Real.log P → 0 ≤ z → z ≤ 1 / 2 →
      (∑ n ∈ S, |smoothCorrection (Nat.primesLE P) z n| / (n : ℝ) *
        (Real.log n) ^ k) ≤
        A * (k.factorial : ℝ) * (Real.log P) ^ (Real.exp 1 + k) := by
  obtain ⟨A, hA, hbound⟩ := smoothCorrection_shifted_bound hM
  refine ⟨A, hA, fun P S z k hP hlog hz hzhalf => ?_⟩
  have hlogpos : 0 < Real.log P := by linarith
  calc
    _ ≤ ((k.factorial : ℝ) / (1 / Real.log P) ^ k) *
        ∑ n ∈ S, |smoothCorrection (Nat.primesLE P) z n| /
          (n : ℝ) ^ (1 - 1 / Real.log P) :=
      smoothCorrection_log_moment_le _ _ k z (by positivity)
    _ ≤ ((k.factorial : ℝ) / (1 / Real.log P) ^ k) *
        (A * (Real.log P) ^ (Real.exp 1)) :=
      mul_le_mul_of_nonneg_left (hbound P S z hP hlog hz hzhalf) (by positivity)
    _ = _ := by
      rw [Real.rpow_add hlogpos, Real.rpow_natCast]
      simp only [one_div, inv_pow, div_inv_eq_mul]
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RoughSelbergDelange.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

noncomputable def sdPolynomial (c : ℕ → ℝ) (z : ℝ) (H : ℕ) (L : ℝ) : ℝ :=
  ∑ j ∈ range (H + 1), c j * L ^ (z - 1 - j)

noncomputable def roughSquarefreeSummatory (E : Finset ℕ) (z Y : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, roughSquarefreeWeight E z n

theorem square_root_truncation_conditions {Y : ℝ} {V : ℕ}
    (hY : 9 ≤ Y) (hV : (V : ℝ) ^ 2 ≤ Y) :
    V ≤ ⌊Y⌋₊ ∧ ∀ v ∈ Ioc 0 V,
      3 ≤ Y / (v : ℝ) ∧ Real.log Y / 2 ≤ Real.log (Y / (v : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
  refine ⟨Nat.le_floor (by nlinarith), fun v hv => ?_⟩
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (mem_Ioc.mp hv).1
  have hvV : (v : ℝ) ≤ V := by exact_mod_cast (mem_Ioc.mp hv).2
  have hv2 : (v : ℝ) ^ 2 ≤ Y := by nlinarith
  constructor
  · apply (le_div_iff₀ hv0).mpr
    nlinarith
  · have hlog := Real.log_le_log (sq_pos_of_pos hv0) hv2
    rw [Real.log_pow] at hlog
    rw [Real.log_div hY0.ne' hv0.ne']
    norm_num at hlog
    linarith

theorem roughSquarefreeSummatory_split (E : Finset ℕ) (z Y : ℝ)
    (V : ℕ) (hV : V ≤ ⌊Y⌋₊) :
    roughSquarefreeSummatory E z Y =
      (∑ v ∈ Ioc 0 V, smoothCorrection E z v * squarefreeSummatory z (Y / v)) +
        roughConvolutionTail E z ⌊Y⌋₊ V := by
  unfold roughSquarefreeSummatory
  rw [roughSquarefreeWeight_summatory,
    ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le V) hV, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  apply sum_congr rfl
  intro v _
  simp only [squarefreeSummatory, Nat.floor_div_natCast]

theorem smallConvolution_SD_error (E : Finset ℕ) (c : ℕ → ℝ)
    (z Y : ℝ) (H V : ℕ) {C : ℝ} (hC : 0 ≤ C) (hY : 1 < Y)
    (hz : z ≤ 1)
    (hSD : ∀ X : ℝ, 3 ≤ X →
      |squarefreeSummatory z X - X * sdPolynomial c z H (Real.log X)| ≤
        C * X * (Real.log X) ^ (z - 2 - H))
    (hsize : ∀ v ∈ Ioc 0 V, 3 ≤ Y / (v : ℝ))
    (hlog : ∀ v ∈ Ioc 0 V, Real.log Y / 2 ≤ Real.log (Y / (v : ℝ))) :
    |(∑ v ∈ Ioc 0 V, smoothCorrection E z v * squarefreeSummatory z (Y / v)) -
      Y * ∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
        sdPolynomial c z H (Real.log (Y / v))| ≤
      C * Y * (Real.log Y / 2) ^ (z - 2 - H) *
        ∑ v ∈ Ioc 0 V, |smoothCorrection E z v| / (v : ℝ) := by
  have hlogpos : 0 < Real.log Y / 2 := div_pos (Real.log_pos hY) (by norm_num)
  have hexp : z - 2 - (H : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg H (α := ℝ)]
  have heq : (∑ v ∈ Ioc 0 V, smoothCorrection E z v * squarefreeSummatory z (Y / v)) -
      Y * ∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
        sdPolynomial c z H (Real.log (Y / v)) =
      ∑ v ∈ Ioc 0 V, smoothCorrection E z v *
        (squarefreeSummatory z (Y / v) -
          (Y / v) * sdPolynomial c z H (Real.log (Y / v))) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [heq, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v hv
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (mem_Ioc.mp hv).1
  have hpow := Real.rpow_le_rpow_of_nonpos hlogpos (hlog v hv) hexp
  rw [abs_mul]
  calc
    _ ≤ |smoothCorrection E z v| *
        (C * (Y / v) * (Real.log (Y / v)) ^ (z - 2 - H)) :=
      mul_le_mul_of_nonneg_left (hSD _ (hsize v hv)) (abs_nonneg _)
    _ ≤ |smoothCorrection E z v| *
        (C * (Y / v) * (Real.log Y / 2) ^ (z - 2 - H)) := by
      gcongr
    _ = _ := by ring


theorem roughSelbergDelange_truncated
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput) {z : ℝ}
    (hz : z = 1 / 4 ∨ z = 1 / 2) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant z ∧ 0 < c 0 ∧
      ∀ H : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Finset ℕ) (Y : ℝ) (V : ℕ),
        1 < Y → V ≤ ⌊Y⌋₊ →
        (∀ v ∈ Ioc 0 V, 3 ≤ Y / (v : ℝ)) →
        (∀ v ∈ Ioc 0 V, Real.log Y / 2 ≤ Real.log (Y / (v : ℝ))) →
        |roughSquarefreeSummatory E z Y -
          Y * ∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
            sdPolynomial c z H (Real.log (Y / v))| ≤
          C * Y * (Real.log Y / 2) ^ (z - 2 - H) *
            (∑ v ∈ Ioc 0 V, |smoothCorrection E z v| / (v : ℝ)) +
              |roughConvolutionTail E z ⌊Y⌋₊ V| := by
  obtain ⟨c, hc0, hcpos, horders⟩ := hSD z hz
  refine ⟨c, hc0, hcpos, fun H => ?_⟩
  obtain ⟨C, hC, hbound⟩ := horders H
  refine ⟨C, hC, fun E Y V hY hV hsize hlog => ?_⟩
  have hz1 : z ≤ 1 := by rcases hz with rfl | rfl <;> norm_num
  have hsmall := smallConvolution_SD_error E c z Y H V hC hY hz1 hbound hsize hlog
  rw [roughSquarefreeSummatory_split E z Y V hV]
  calc
    _ = |((∑ v ∈ Ioc 0 V, smoothCorrection E z v * squarefreeSummatory z (Y / v)) -
        Y * ∑ v ∈ Ioc 0 V, smoothCorrection E z v / (v : ℝ) *
          sdPolynomial c z H (Real.log (Y / v))) +
            roughConvolutionTail E z ⌊Y⌋₊ V| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hsmall (le_refl _))

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeCountChernoff.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem bernoulliSubsetMass_restricted_count_exp (P Q : Finset ℕ) (q : ℕ → ℝ) (s : ℝ) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P q S * Real.exp (s * (S ∩ Q).card)) =
      ∏ p ∈ P ∩ Q, (1 - q p + q p * Real.exp s) := by
  classical
  have hv (S : Finset ℕ) : (∏ p ∈ S, if p ∈ Q then Real.exp s else 1) =
      Real.exp (s * (S ∩ Q).card) := by
    rw [← prod_filter, prod_const, ← Real.exp_nat_mul]
    have hf : S.filter (fun p => p ∈ Q) = S ∩ Q := by ext p; simp
    rw [hf]
    congr 1
    ring
  have h := bernoulliSubsetMass_tilt P q (fun p => if p ∈ Q then Real.exp s else 1)
  simp_rw [hv] at h
  rw [h]
  have heq (p : ℕ) : 1 - q p + q p * (if p ∈ Q then Real.exp s else 1) =
      if p ∈ Q then 1 - q p + q p * Real.exp s else 1 := by
    by_cases hp : p ∈ Q <;> simp [hp]
  simp_rw [heq]
  rw [← prod_filter]
  congr 1

theorem bernoulliSubsetMass_restricted_count_exp_bound (P Q : Finset ℕ)
    (q : ℕ → ℝ) (s : ℝ) (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P q S * Real.exp (s * (S ∩ Q).card)) ≤
      Real.exp ((Real.exp s - 1) * ∑ p ∈ P ∩ Q, q p) := by
  rw [bernoulliSubsetMass_restricted_count_exp]
  calc
    _ ≤ ∏ p ∈ P ∩ Q, Real.exp ((Real.exp s - 1) * q p) := by
      apply prod_le_prod₀
      · intro p hp
        have hpP := (mem_inter.mp hp).1
        exact add_nonneg (sub_nonneg.mpr (hq p hpP).2)
          (mul_nonneg (hq p hpP).1 (Real.exp_pos _).le)
      · intro p _
        have h := Real.add_one_le_exp ((Real.exp s - 1) * q p)
        nlinarith
    _ = _ := by rw [← Real.exp_sum, ← mul_sum]


theorem bernoulliSubsetMass_restricted_count_tail (P Q : Finset ℕ)
    (q : ℕ → ℝ) (s r : ℝ) (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1) :
    (∑ S ∈ P.powerset, if s * r ≤ s * (S ∩ Q).card then bernoulliSubsetMass P q S else 0) ≤
      Real.exp (-s * r + (Real.exp s - 1) * ∑ p ∈ P ∩ Q, q p) := by
  classical
  have hmark : Real.exp (s * r) *
      (∑ S ∈ P.powerset, if s * r ≤ s * (S ∩ Q).card then bernoulliSubsetMass P q S else 0) ≤
        ∑ S ∈ P.powerset, bernoulliSubsetMass P q S * Real.exp (s * (S ∩ Q).card) := by
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    have hmass := bernoulliSubsetMass_nonneg (mem_powerset.mp hS) hq
    split_ifs with h
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hmass
    · simpa only [mul_zero] using mul_nonneg hmass (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left
    (hmark.trans (bernoulliSubsetMass_restricted_count_exp_bound P Q q s hq)) (Real.exp_pos (-s * r)).le
  have he : Real.exp (-s * r) * Real.exp (s * r) = 1 := by
    rw [← Real.exp_add]
    rw [show -s * r + s * r = 0 by ring, Real.exp_zero]
  simpa only [← mul_assoc, he, one_mul, ← Real.exp_add] using h

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeNormalizerUpper.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem primeNormalizer_upper
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X Y z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ z → z ≤ 1 →
      primeNormalizer (largePrimeSet Y X) z ≤ A * (Real.log X / Real.log Y) ^ z := by
  obtain ⟨C, hC, hinterval⟩ := prime_interval_mertens_error hM
  refine ⟨Real.exp (2 + 2 * C / Real.log 2), Real.exp_pos _, ?_⟩
  intro X Y z hX hXY hz hz1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hQ : ∀ p ∈ largePrimeSet Y X, p.Prime :=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p ∈ largePrimeSet Y X, 1 < p :=
    fun p hp => (hQ p hp).one_lt
  have hlocal := prime_log_product_error (largePrimeSet Y X) hQ hz hz1 (by decide : (1 : ℕ) ≠ 0) hcut
  have hsum := hinterval X Y hX hXY
  have hlogratio : Real.log (Real.log Y / Real.log X) = Real.log (Real.log Y) - Real.log (Real.log X) :=
    Real.log_div hlogY.ne' hlogX.ne'
  have hdivX : C / Real.log X ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC hlog2 (Real.log_le_log (by norm_num) hX)
  have hdivY : C / Real.log Y ≤ C / Real.log 2 :=
    div_le_div_of_nonneg_left hC hlog2 (Real.log_le_log (by norm_num) (hX.trans hXY))
  have hsumlow := (abs_le.mp hsum).1
  have hlocalup := (abs_le.mp hlocal).2
  have hzsq : z ^ 2 ≤ 1 := by nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hsumlow hz
  have hsumerr : z * (C / Real.log Y + C / Real.log X) ≤ 2 * C / Real.log 2 := by
    calc
      _ ≤ 1 * (C / Real.log Y + C / Real.log X) :=
        mul_le_mul_of_nonneg_right hz1 (by positivity)
      _ = C / Real.log Y + C / Real.log X := one_mul _
      _ ≤ C / Real.log 2 + C / Real.log 2 := add_le_add hdivY hdivX
      _ = _ := by ring
  have hlogbound : Real.log (primeNormalizer (largePrimeSet Y X) z) ≤
      2 + 2 * C / Real.log 2 - z * Real.log (Real.log Y / Real.log X) := by
    change Real.log (primeNormalizer (largePrimeSet Y X) z) +
      z * (∑ p ∈ largePrimeSet Y X, 1 / (p : ℝ)) ≤ 2 * z ^ 2 / (1 : ℕ) at hlocalup
    rw [hlogratio]
    norm_num only [Nat.cast_one, div_one] at hlocalup
    nlinarith
  have hpositive : 0 < primeNormalizer (largePrimeSet Y X) z := by
    apply prod_pos
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hQ p hp).one_lt
    have hfrac : z / (p : ℝ) < 1 := (div_lt_one hp0).mpr (hz1.trans_lt hp1)
    linarith
  calc
    _ = Real.exp (Real.log (primeNormalizer (largePrimeSet Y X) z)) := (Real.exp_log hpositive).symm
    _ ≤ Real.exp (2 + 2 * C / Real.log 2 - z * Real.log (Real.log Y / Real.log X)) :=
      Real.exp_le_exp.mpr hlogbound
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos (div_pos hlogX hlogY),
        Real.log_div hlogX.ne' hlogY.ne', Real.log_div hlogY.ne' hlogX.ne']
      congr 2
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairPushforward.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Finset

theorem primeProductPair_weighted_sum (P : Finset ℕ) (z : ℝ)
    (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) :
    (∑ ac ∈ S, f ac * (primeProductMass P z ac.1 * primeProductMass P z ac.2)) =
      ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
        if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ S then
          f (∏ p ∈ A, p, ∏ p ∈ D, p) *
            (bernoulliSubsetMass P (fun p => z / p) A * bernoulliSubsetMass P (fun p => z / p) D)
        else 0 := by
  classical
  unfold primeProductMass
  simp_rw [sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  have hpoint (ac : ℕ × ℕ) :
      f ac * ((if (∏ p ∈ A, p) = ac.1 then bernoulliSubsetMass P (fun p => z / p) A else 0) *
        (if (∏ p ∈ D, p) = ac.2 then bernoulliSubsetMass P (fun p => z / p) D else 0)) =
      if ac = (∏ p ∈ A, p, ∏ p ∈ D, p) then
        f ac * (bernoulliSubsetMass P (fun p => z / p) A * bernoulliSubsetMass P (fun p => z / p) D)
      else 0 := by
    rcases ac with ⟨a, c⟩
    by_cases ha : (∏ p ∈ A, p) = a <;> by_cases hc : (∏ p ∈ D, p) = c
    all_goals simp only [ha, hc, ite_true, ite_false, zero_mul, mul_zero, Prod.mk.injEq]
    all_goals simp_all only [eq_comm, and_self, and_true, and_false, ite_false]
  simp_rw [hpoint]
  simp

theorem primeProductPair_sum_event (P : Finset ℕ) (z : ℝ) (S : Finset (ℕ × ℕ)) :
    (∑ ac ∈ S, primeProductMass P z ac.1 * primeProductMass P z ac.2) =
      ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
        if (∏ p ∈ A, p, ∏ p ∈ D, p) ∈ S then
          bernoulliSubsetMass P (fun p => z / p) A * bernoulliSubsetMass P (fun p => z / p) D
        else 0 := by
  simpa only [one_mul] using primeProductPair_weighted_sum P z S (fun _ => 1)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/ConsecutivePrimeHits.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def consecutivePrimeHit {p : ℕ} (r : ZMod p) : Bool × Bool :=
  (decide (r = 0), decide (r = -1))

noncomputable def consecutiveHitMass (q : ℝ) (v : Bool × Bool) : ℝ :=
  if v.1 then (if v.2 then 0 else q) else (if v.2 then q else 1 - 2*q)

noncomputable def independentHitMass (q : ℝ) (v : Bool × Bool) : ℝ :=
  bernoulliBitMass q v.1 * bernoulliBitMass q v.2

open Classical in
theorem consecutivePrimeHit_fiber {p : ℕ} (hp : p.Prime) (v : Bool × Bool) :
    let : NeZero p := ⟨hp.ne_zero⟩
    (∑ r : ZMod p, if consecutivePrimeHit r = v then (1 / (p : ℝ)) else 0) =
      consecutiveHitMass (1 / (p : ℝ)) v := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hne : (0 : ZMod p) ≠ -1 := by
    intro h
    have : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h.symm
    exact hp.ne_one (ZMod.one_eq_zero_iff.mp this)
  rcases v with ⟨b,c⟩
  cases b <;> cases c
  · have he (r : ZMod p) :
        (if consecutivePrimeHit r = (false, false) then (1 / (p : ℝ)) else 0) =
          (1 / (p : ℝ)) - (if r = 0 then (1 / (p : ℝ)) else 0) -
            (if r = -1 then (1 / (p : ℝ)) else 0) := by
      by_cases h0 : r = 0 <;> by_cases h1 : r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [consecutivePrimeHit, h0, h1, hne, Ne.symm hne]
    simp_rw [he]
    simp only [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true, consecutiveHitMass, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · have he (r : ZMod p) :
        (if consecutivePrimeHit r = (false, true) then (1 / (p : ℝ)) else 0) =
          if r = -1 then (1 / (p : ℝ)) else 0 := by
      by_cases h0 : r = 0 <;> by_cases h1 : r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [consecutivePrimeHit, h0, h1, hne, Ne.symm hne]
    simp_rw [he]
    simp [consecutiveHitMass]
  · have he (r : ZMod p) :
        (if consecutivePrimeHit r = (true, false) then (1 / (p : ℝ)) else 0) =
          if r = 0 then (1 / (p : ℝ)) else 0 := by
      by_cases h0 : r = 0 <;> by_cases h1 : r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [consecutivePrimeHit, h0, h1, hne, Ne.symm hne]
    simp_rw [he]
    simp [consecutiveHitMass]
  · have he (r : ZMod p) :
        (if consecutivePrimeHit r = (true, true) then (1 / (p : ℝ)) else 0) = 0 := by
      by_cases h0 : r = 0 <;> by_cases h1 : r = -1
      · exact False.elim (hne (h0.symm.trans h1))
      all_goals simp [consecutivePrimeHit, h0, h1, hne, Ne.symm hne]
    simp_rw [he]
    simp [consecutiveHitMass]

theorem consecutiveHitMass_nonneg {q : ℝ} (hq : 0 ≤ q) (h2 : 2*q ≤ 1)
    (v : Bool × Bool) : 0 ≤ consecutiveHitMass q v := by
  rcases v with ⟨b,c⟩
  cases b <;> cases c <;> simp only [consecutiveHitMass, Bool.false_eq_true,
    ite_false, ite_true] <;> linarith

theorem consecutiveHitMass_sum (q : ℝ) : ∑ v, consecutiveHitMass q v = 1 := by
  simp [Fintype.sum_prod_type, consecutiveHitMass]
  ring

theorem independentHitMass_sum (q : ℝ) : ∑ v, independentHitMass q v = 1 := by
  simp [Fintype.sum_prod_type, independentHitMass, bernoulliBitMass]
  ring

theorem consecutiveHitMass_l1 (q : ℝ) :
    (∑ v, |consecutiveHitMass q v - independentHitMass q v|) = 4*q^2 := by
  have hneg : 1 - 2*q - (1-q)*(1-q) = -q^2 := by ring
  have hpos : q - (1-q)*q = q^2 := by ring
  have hpos' : q - q*(1-q) = q^2 := by ring
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, consecutiveHitMass,
    independentHitMass, bernoulliBitMass, Bool.false_eq_true, ite_false, ite_true,
    zero_sub, abs_neg, hneg, hpos, hpos', abs_of_nonneg (sq_nonneg q)]
  simp only [← pow_two, abs_of_nonneg (sq_nonneg q)]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimePairLocalSieve.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

noncomputable def primePairRoots (p h : ℕ) : Finset (ZMod p) := {0,-(h:ZMod p)}

lemma primePairRoots_card (p h : ℕ) :
    (primePairRoots p h).card = if p ∣ h then 1 else 2 := by
  classical
  by_cases hh : p ∣ h
  · have hz : (h:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff h p).mpr hh
    simp [primePairRoots,hz,hh]
  · have hz : (h:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff h p).mp hh
    simp [primePairRoots,hh,hz]

lemma primePairRoots_mem (p h n : ℕ) :
    (n:ZMod p) ∈ primePairRoots p h ↔ p ∣ n ∨ p ∣ n+h := by
  classical
  simp only [primePairRoots,mem_insert,mem_singleton]
  rw [ZMod.natCast_eq_zero_iff]
  have he : (n:ZMod p) = -(h:ZMod p) ↔ p ∣ n+h := by
    rw [eq_neg_iff_add_eq_zero,←Nat.cast_add,ZMod.natCast_eq_zero_iff]
  exact or_congr_right he

lemma primePair_local_factor_bound {p h : ℕ} (hp : p.Prime) :
    0 ≤ 1-((primePairRoots p h).card:ℝ)/(p:ℝ) ∧
    1-((primePairRoots p h).card:ℝ)/(p:ℝ) ≤
      (1-1/(p:ℝ))^2*(if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hu : 0 < 1-1/(p:ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one hp0).mpr (by linarith)
  rw [primePairRoots_card]
  split_ifs with hh
  · norm_num only [Nat.cast_one]
    constructor
    · exact hu.le
    · have he : (1-1/(p:ℝ))^2*(1-1/(p:ℝ))⁻¹ = 1-1/(p:ℝ) := by field_simp
      rw [he]
  · norm_num only [Nat.cast_ofNat,mul_one]
    constructor
    · exact sub_nonneg.mpr ((div_le_one hp0).mpr hp2)
    · simp only [div_eq_mul_inv,one_mul]
      nlinarith [sq_nonneg ((p:ℝ)⁻¹)]

lemma primePair_local_product_bound {P : Finset ℕ} {h : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hh : 0 < h) :
    (∏ p ∈ P, (1-((primePairRoots p h).card:ℝ)/(p:ℝ))) ≤
      (h:ℝ)/h.totient * (∏ p ∈ P, (1-1/(p:ℝ)))^2 := by
  classical
  have hfactor (p : ℕ) (hp : p.Prime) : 0 < 1-1/(p:ℝ) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hsub : P.filter (fun p => p ∣ h) ⊆ h.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hP p (mem_filter.mp hp).1,(mem_filter.mp hp).2,hh.ne'⟩
  have hprod : (∏ p ∈ P, if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1) ≤
      ∏ p ∈ h.primeFactors, (1-1/(p:ℝ))⁻¹ := by
    rw [←prod_filter]
    apply prod_le_prod_of_subset_of_one_le₀ hsub
    · intro p hp
      exact inv_nonneg.mpr (hfactor p (Nat.prime_of_mem_primeFactors (hsub hp))).le
    · intro p hp _
      apply (one_le_inv₀ (hfactor p (Nat.prime_of_mem_primeFactors hp))).mpr
      exact sub_le_self _ (by positivity)
  have htot : (h:ℝ)/h.totient = ∏ p ∈ h.primeFactors, (1-1/(p:ℝ))⁻¹ := by
    have he := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors h)
    have he' : (h.totient:ℝ) = (h:ℝ)*∏ p ∈ h.primeFactors, (1-1/(p:ℝ)) := by
      simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,one_div] using he
    have hhp : (0:ℝ) < ∏ p ∈ h.primeFactors, (1-1/(p:ℝ)) :=
      prod_pos (fun p hp => hfactor p (Nat.prime_of_mem_primeFactors hp))
    rw [he',prod_inv_distrib]
    have hh0 : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  calc
    _ ≤ ∏ p ∈ P, ((1-1/(p:ℝ))^2*(if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1)) :=
      prod_le_prod₀ (fun p hp => (primePair_local_factor_bound (hP p hp)).1)
        (fun p hp => (primePair_local_factor_bound (hP p hp)).2)
    _ = (∏ p ∈ P, (1-1/(p:ℝ)))^2 *
        (∏ p ∈ P, if p ∣ h then (1-1/(p:ℝ))⁻¹ else 1) := by rw [prod_mul_distrib,prod_pow]
    _ ≤ (∏ p ∈ P, (1-1/(p:ℝ)))^2 * ((h:ℝ)/h.totient) :=
      mul_le_mul_of_nonneg_left (hprod.trans_eq htot.symm) (sq_nonneg _)
    _ = _ := mul_comm _ _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RamanujanDivisorFormula.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def ramanujanSum (q : ℕ) [NeZero q] (h : ZMod q) : ℂ :=
  ∑ r : (ZMod q)ˣ, ZMod.stdAddChar (h*(r : ZMod q))

theorem ramanujanSum_zero (q : ℕ) [NeZero q] :
    ramanujanSum q 0 = q.totient := by
  simp [ramanujanSum,ZMod.card_units_eq_totient]

theorem ramanujanSum_unit {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ramanujanSum q u = (μ q : ℂ) := ramanujan_sum_unit_frequency u

theorem sum_nthRoots_power (q : ℕ) (hq : 0 < q) (k : ℕ) :
    (∑ z ∈ Polynomial.nthRootsFinset q (1 : ℂ), z^k) =
      if q ∣ k then (q : ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [nthRoots_image_stdAddChar,sum_image]
  · simp_rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp_rw [mul_comm (k : ZMod q)]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
    simp only [ZMod.card,ZMod.natCast_eq_zero_iff]
    split_ifs <;> simp
  · exact fun _ _ _ _ h => ZMod.injective_stdAddChar h

theorem sum_primitiveRoots_power (q : ℕ) (hq : 0 < q) (k : ℕ) :
    (∑ z ∈ primitiveRoots q ℂ, z^k) =
      ∑ d ∈ q.divisorsAntidiagonal, (μ d.1 : ℂ)*
        (if d.2 ∣ k then (d.2 : ℂ) else 0) := by
  have hdiv : ∀ n > 0, (∑ d ∈ n.divisors, ∑ z ∈ primitiveRoots d ℂ, z^k) =
      if n ∣ k then (n : ℂ) else 0 := by
    intro n hn
    rw [← sum_nthRoots_power n hn k,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,sum_biUnion]
    intro i _ j _ hij
    exact IsPrimitiveRoot.disjoint hij
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hdiv) q hq).symm

theorem ramanujanSum_divisor_formula (q : ℕ) [NeZero q] (k : ℕ) :
    ramanujanSum q (k : ZMod q) =
      ∑ d ∈ q.divisorsAntidiagonal, (μ d.1 : ℂ)*
        (if d.2 ∣ k then (d.2 : ℂ) else 0) := by
  rw [← sum_primitiveRoots_power q (NeZero.pos q) k,primitiveRoots_image_units,sum_image]
  · unfold ramanujanSum
    apply sum_congr rfl
    intro r _
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  · exact fun _ _ _ _ h => Units.val_injective (ZMod.injective_stdAddChar h)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DivisorSumReindex.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_Ioc_divisors_reindex {R : Type*} [AddCommMonoid R]
    (G : ℕ → ℕ → R) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, G d (n/d)) =
      ∑ d ∈ Ioc 0 X, ∑ k ∈ Ioc 0 (X/d), G d k := by
  have hprod : (∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, G d (n/d)) =
      ∑ x ∈ (Ioc 0 X ×ˢ Ioc 0 X).filter (fun x => x.1*x.2 ≤ X), G x.1 x.2 := by
    calc
      _ = ∑ n ∈ Ioc 0 X, ∑ x ∈ (Ioc 0 X ×ˢ Ioc 0 X).filter
          (fun x => x.1*x.2=n), G x.1 x.2 := by
        apply sum_congr rfl
        intro n hn
        rw [←Nat.sum_divisorsAntidiagonal G,
          Nat.divisorsAntidiagonal_eq_prod_filter_of_le (mem_Ioc.mp hn).1.ne' (mem_Ioc.mp hn).2]
      _ = _ := by
        simp_rw [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        obtain ⟨hx1,hx2⟩ := mem_product.mp hx
        have hpos : 0 < x.1*x.2 := Nat.mul_pos (mem_Ioc.mp hx1).1 (mem_Ioc.mp hx2).1
        simp [hpos,eq_comm]
  rw [hprod,sum_filter,sum_product]
  apply sum_congr rfl
  intro d hd
  simp only [sum_ite,not_le,sum_const_zero,add_zero]
  congr 1
  ext k
  simp only [mem_filter,mem_Ioc]
  have hd0 := (mem_Ioc.mp hd).1
  constructor
  · rintro ⟨⟨hk0,hkX⟩,hmul⟩
    exact ⟨hk0,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hmul)⟩
  · rintro ⟨hk0,hkdiv⟩
    have hmul := (Nat.le_div_iff_mul_le hd0).mp hkdiv
    exact ⟨⟨hk0,hkdiv.trans (Nat.div_le_self _ _)⟩,by simpa [mul_comm] using hmul⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeDivisorReindex.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem sum_prime_divisors_reindex {R : Type*} [AddCommMonoid R]
    (G : ℕ → ℕ → R) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ p ∈ n.primeFactors, G p (n/p)) =
      ∑ p ∈ Nat.primesLE N, ∑ m ∈ Ioc 0 (N/p), G p m := by
  have hprime : (Ioc 0 N).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [mem_filter,mem_Ioc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp0,hpN⟩,hp⟩
      exact ⟨hpN,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨⟨hp.pos,hpN⟩,hp⟩
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ p ∈ n.divisors, if p.Prime then G p (n/p) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [Nat.primeFactors_eq_to_filter_divisors_prime,sum_filter]
    _ = ∑ p ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/p), if p.Prime then G p m else 0 :=
      sum_Ioc_divisors_reindex (fun p m => if p.Prime then G p m else 0) N
    _ = ∑ p ∈ (Ioc 0 N).filter Nat.Prime, ∑ m ∈ Ioc 0 (N/p), G p m := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases hpp : p.Prime <;> simp [hpp]
    _ = _ := by rw [hprime]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeLogarithmicIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

lemma squarefree_log_eq_sum_primeFactors {n : ℕ} (hn : Squarefree n) :
    Real.log n = ∑ p ∈ n.primeFactors, Real.log p := by
  have he : (∏ p ∈ n.primeFactors, (p:ℝ)) = (n:ℝ) := by
    rw [←Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
  rw [←he,Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

lemma multiplicative_squarefree_log_identity (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) {n : ℕ} (hn : Squarefree n) :
    f n*Real.log n = ∑ p ∈ n.primeFactors, (f p*f (n/p))*Real.log p := by
  rw [squarefree_log_eq_sum_primeFactors hn,mul_sum]
  apply sum_congr rfl
  intro p hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have hc : p.Coprime (n/p) := Nat.coprime_of_squarefree_mul
    (by simpa only [Nat.mul_div_cancel' hd] using hn)
  rw [←hf.map_mul_of_coprime hc,Nat.mul_div_cancel' hd]


lemma squarefree_supported_log_error (f : ArithmeticFunction ℝ)
    (hf : f.IsMultiplicative) (hb : ∀ n, |f n| ≤ 1)
    (hsupport : ∀ n, ¬Squarefree n → f n = 0) (n : ℕ) :
    |f n*Real.log n - ∑ p ∈ n.primeFactors, (f p*f (n/p))*Real.log p| ≤
      ∑ p ∈ n.primeFactors, if p^2 ∣ n then Real.log p else 0 := by
  by_cases hn : Squarefree n
  · rw [multiplicative_squarefree_log_identity f hf hn,sub_self,abs_zero]
    exact sum_nonneg (fun p hp => by
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le)
      · exact le_rfl)
  · rw [hsupport n hn,zero_mul,zero_sub,abs_neg]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p hp
    obtain ⟨hpprime,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le)
    by_cases hpp : p^2 ∣ n
    · rw [ite_eq_left hpp,abs_mul,abs_of_nonneg hlog,abs_mul]
      have hb' : |f p| * |f (n/p)| ≤ 1 := by
        simpa only [one_mul] using mul_le_mul (hb p) (hb (n/p)) (abs_nonneg _) zero_le_one
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb' hlog
    · have hcof : ¬Squarefree (n/p) := by
        intro hh
        have hnot : ¬p ∣ n/p := by
          intro hd
          apply hpp
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn).mp hd
        have hc : p.Coprime (n/p) := hpprime.coprime_iff_not_dvd.mpr hnot
        have hsf := (Nat.squarefree_mul hc).mpr ⟨hpprime.squarefree,hh⟩
        exact hn (by simpa only [Nat.mul_div_cancel' hpn] using hsf)
      simp [hpp,hsupport (n/p) hcof]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/RequiredPrimeProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

def PrimeProductAvailable (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ A ⊆ S, (∏ p ∈ A, p) = n

open Classical in

theorem independent_site_available_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∑ S ∈ P.powerset, if PrimeProductAvailable n S then
      bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S else 0) ≤ 1/(n : ℝ) := by
  by_cases hav : ∃ A ⊆ P, (∏ p ∈ A, p) = n
  · obtain ⟨A,hAP,hAn⟩ := hav
    have he (S : Finset ℕ) (hS : S ⊆ P) : PrimeProductAvailable n S ↔ A ⊆ S := by
      constructor
      · rintro ⟨R,hRS,hRn⟩
        have hr : R = A := primeProduct_injective hP (hRS.trans hS) hAP (hRn.trans hAn.symm)
        simpa only [hr] using hRS
      · intro hAS
        exact ⟨A,hAS,hAn⟩
    calc
      _ = ∑ S ∈ P.powerset, if A ⊆ S then
          bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S else 0 := by
        apply sum_congr rfl
        intro S hS
        simp only [he S (mem_powerset.mp hS)]
      _ = 1/(n : ℝ) := by rw [independent_site_contains_prime_product P A hAP,hAn]
      _ ≤ _ := le_rfl
  · have he (S : Finset ℕ) (hS : S ⊆ P) : ¬PrimeProductAvailable n S := by
      rintro ⟨A,hAS,hAn⟩
      exact hav ⟨A,hAS.trans hS,hAn⟩
    have hz : (∑ S ∈ P.powerset, if PrimeProductAvailable n S then
        bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S else 0) = 0 := by
      apply sum_eq_zero
      intro S hS
      simp only [he S (mem_powerset.mp hS),ite_false]
    rw [hz]
    positivity

open Classical in
theorem independent_site_large_available_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} {X : ℝ} (hX : 0 < X) (hn : X ≤ (n : ℝ)) :
    (∑ S ∈ P.powerset, if PrimeProductAvailable n S then
      bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S else 0) ≤ 1/X :=
  (independent_site_available_le P hP n).trans (one_div_le_one_div_of_le hX hn)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/LogarithmicScaleBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter
open scoped Topology

theorem eventually_nat_log_linear (A : ℝ) :
    ∀ᶠ B : ℕ in atTop, A*Real.log B ≤ (B:ℝ) := by
  have hlim : Tendsto (fun B : ℕ => A*Real.log B/(B:ℝ)) atTop (𝓝 0) := by
    have h := ((log_power_div_power_tendsto_zero 1 (by norm_num : (0:ℝ) < 1)).const_mul A).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_div_assoc] using h
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 1] with B hsmall hB
  have hB0 : (0:ℝ) < B := by exact_mod_cast hB
  exact (div_le_one hB0).mp hsmall

theorem eventually_nat_one_add_log_power {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, 1+Real.log B ≤ 2*(B:ℝ)^δ := by
  have hlim : Tendsto (fun B : ℕ => Real.log B/(B:ℝ)^δ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      (log_power_div_power_tendsto_zero 1 hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 1] with B hsmall hB
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hp : 0 < (B:ℝ)^δ := Real.rpow_pos_of_pos (by linarith) δ
  have hl : Real.log B ≤ (B:ℝ)^δ := (div_le_one hp).mp hsmall
  have h1 : 1 ≤ (B:ℝ)^δ := Real.one_le_rpow hB1 hδ.le
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeLogIntervals.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem prime_power_interval_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ => ∑ p ∈ largePrimeSet (x^b) (x^a), 1/(p : ℝ))
      atTop (𝓝 (Real.log b-Real.log a)) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨M,hM⟩ := primeReciprocalSum_remainder_tendsto primeReciprocalMertensInput
  have hlim := ((hM.comp (tendsto_rpow_atTop hb)).sub
    (hM.comp (tendsto_rpow_atTop ha))).add_const (Real.log b-Real.log a)
  have heq : (fun x : ℝ =>
      (primeReciprocalSum (x^b)-Real.log (Real.log (x^b))) -
      (primeReciprocalSum (x^a)-Real.log (Real.log (x^a))) +
        (Real.log b-Real.log a)) =ᶠ[atTop]
      (fun x : ℝ => ∑ p ∈ largePrimeSet (x^b) (x^a), 1/(p : ℝ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx
    rw [largePrimeSet_reciprocal_eq (Real.rpow_nonneg hx0.le a)
      (Real.rpow_le_rpow_of_exponent_le hx.le hab),
      Real.log_rpow hx0,Real.log_rpow hx0,
      Real.log_mul hb.ne' hlog.ne',Real.log_mul ha.ne' hlog.ne']
    ring
  simpa only [sub_self,zero_add] using hlim.congr' heq

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeLogMeasure.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology NNReal ENNReal

noncomputable def finiteDirac (t : ℝ) : FiniteMeasure ℝ :=
  ⟨Measure.dirac t, inferInstance⟩

noncomputable def primeLogMeasure (c x : ℝ) : FiniteMeasure ℝ :=
  ∑ p ∈ largePrimeSet x (x^c),
    (Real.toNNReal (1/(p : ℝ))) • finiteDirac (Real.log p/Real.log x)

open Classical in
theorem primeLogMeasure_apply (c x : ℝ) (s : Set ℝ) :
    ((primeLogMeasure c x) s : ℝ) =
      ∑ p ∈ largePrimeSet x (x^c),
        if Real.log p/Real.log x ∈ s then 1/(p : ℝ) else 0 := by
  classical
  unfold primeLogMeasure
  induction largePrimeSet x (x^c) using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    simp only [sum_insert hp, FiniteMeasure.coeFn_add, Pi.add_apply,
      NNReal.coe_add, FiniteMeasure.smul_apply, smul_eq_mul, NNReal.coe_mul, ih]
    congr 1
    by_cases h : Real.log p/Real.log x ∈ s <;>
      simp [finiteDirac, Measure.dirac_apply, h]

theorem logPrimeLocation_mem_Ioc {x : ℝ} (hx : 1 < x) {p : ℕ}
    (hp : 0 < p) (a b : ℝ) :
    Real.log p/Real.log x ∈ Set.Ioc a b ↔ x^a < p ∧ (p : ℝ) ≤ x^b := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [Set.mem_Ioc, lt_div_iff₀ hlog, div_le_iff₀ hlog]
  constructor
  · rintro ⟨ha,hb⟩
    constructor
    · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 a) hp0).mp
      simpa only [Real.log_rpow hx0, mul_comm] using ha
    · apply (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 b)).mp
      simpa only [Real.log_rpow hx0, mul_comm] using hb
  · rintro ⟨ha,hb⟩
    constructor
    · have := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 a) hp0).mpr ha
      simpa only [Real.log_rpow hx0, mul_comm] using this
    · have := (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hx0 b)).mpr hb
      simpa only [Real.log_rpow hx0, mul_comm] using this

theorem primeLogMeasure_Ioc {c x a b : ℝ} (hx : 1 < x)
    (hca : c ≤ a) (hb : b ≤ 1) :
    ((primeLogMeasure c x) (Set.Ioc a b) : ℝ) =
      ∑ p ∈ largePrimeSet (x^b) (x^a), 1/(p : ℝ) := by
  classical
  rw [primeLogMeasure_apply]
  trans ∑ p ∈ (largePrimeSet x (x^c)).filter (fun p : ℕ => Real.log p/Real.log x ∈ Set.Ioc a b), 1/(p : ℝ)
  · symm
    convert sum_filter (s := largePrimeSet x (x^c)) (p := fun p : ℕ => Real.log p/Real.log x ∈ Set.Ioc a b) (f := fun p => 1/(p : ℝ)) using 1
    congr 3
    funext p
    split_ifs <;> rfl
  apply sum_congr
  · ext p
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hcb : x^c ≤ x^a := Real.rpow_le_rpow_of_exponent_le hx.le hca
    have hbx : x^b ≤ x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le hb
    simp only [mem_filter, largePrimeSet, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpN,hp⟩,hpc⟩,hloc⟩
      obtain ⟨hpa,hpb⟩ := (logPrimeLocation_mem_Ioc hx hp.pos a b).mp hloc
      exact ⟨⟨Nat.le_floor hpb,hp⟩,hpa⟩
    · rintro ⟨⟨hpN,hp⟩,hpa⟩
      have hpb : (p : ℝ) ≤ x^b := (Nat.le_floor_iff (Real.rpow_nonneg hx0.le b)).mp hpN
      exact ⟨⟨⟨Nat.le_floor (hpb.trans hbx),hp⟩,hcb.trans_lt hpa⟩,
        (logPrimeLocation_mem_Ioc hx hp.pos a b).mpr ⟨hpa,hpb⟩⟩
  · intros; rfl

theorem primeLogMeasure_interval_tendsto {c a b : ℝ}
    (ha : 0 < a) (hca : c ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun x => ((primeLogMeasure c x) (Set.Ioc a b) : ℝ))
      atTop (𝓝 (Real.log b-Real.log a)) := by
  apply (prime_power_interval_tendsto ha hab).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (primeLogMeasure_Ioc hx hca hb).symm

noncomputable def logIntervalVolume (c : ℝ) : FiniteMeasure ℝ :=
  ⟨volume.restrict (Set.Ioc (Real.log c) 0), inferInstance⟩

noncomputable def logarithmicPrimeMeasure (c : ℝ) : FiniteMeasure ℝ :=
  (logIntervalVolume c).map Real.exp

theorem logarithmicPrimeMeasure_Ioc {c a b : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((logarithmicPrimeMeasure c) (Set.Ioc a b) : ℝ) = Real.log b-Real.log a := by
  have ha : 0 < a := hc.trans_le hca
  have hb0 : 0 < b := ha.trans_le hab
  have hpre : Real.exp ⁻¹' Set.Ioc a b = Set.Ioc (Real.log a) (Real.log b) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioc, ← Real.log_lt_iff_lt_exp ha,
      ← Real.le_log_iff_exp_le hb0]
  have hsub : Set.Ioc (Real.log a) (Real.log b) ⊆ Set.Ioc (Real.log c) 0 := by
    intro t ht
    exact ⟨(Real.log_le_log hc hca).trans_lt ht.1,
      ht.2.trans (Real.log_nonpos hb0.le hb)⟩
  rw [logarithmicPrimeMeasure, FiniteMeasure.map_apply _ Real.measurable_exp measurableSet_Ioc,
    hpre, logIntervalVolume, FiniteMeasure.mk_apply, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log ha hab))

end JointDickman

end OAI

end
