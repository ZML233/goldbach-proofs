import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledSiteResponse
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeProductLocalLaw
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientWeights.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def coefficientScale (B : ℕ) : ℝ :=
  Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 2 : ℝ)

noncomputable def coefficientWeight (B n : ℕ) : ℝ :=
  coefficientScale B * roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n

noncomputable def coefficientModel (c : ℕ → ℝ) (H B : ℕ) (Y : ℝ) : ℝ :=
  coefficientScale B * (Y * ∑ j ∈ range (H + 1),
    roughCoefficient c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) j *
      (Real.log Y) ^ ((1 / 2 : ℝ) - 1 - j))

noncomputable def coefficientDensity (c : ℕ → ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
  coefficientScale B * roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) H (B * s)

theorem coefficientScale_nonneg (B : ℕ) : 0 ≤ coefficientScale B := by
  unfold coefficientScale
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)

theorem coefficientWeight_nonneg (B n : ℕ) : 0 ≤ coefficientWeight B n := by
  have hs := coefficientScale_nonneg B
  unfold coefficientWeight roughSquarefreeWeight squarefreeWeight
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity

theorem coefficientScale_eventually_le : ∀ᶠ B : ℕ in atTop, coefficientScale B ≤ B := by
  filter_upwards [auxiliaryRatio_tendsto.eventually_ge_atTop 1, eventually_gt_atTop 1] with B hR hB
  have hp : auxiliaryRatio B ^ (1 / 2 : ℝ) ≤ auxiliaryRatio B := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 / 2 : ℝ) ≤ 1))
  calc
    coefficientScale B ≤ Real.log (auxiliaryCutoff B) * auxiliaryRatio B :=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _ = B := by rw [mul_comm, auxiliaryRatio_mul_log hB]

open Classical in
theorem coefficientProgression_eq {q : ℕ} (r : ZMod q) (B : ℕ) (Y : ℝ) :
    progressionSum (Ioc 0 ⌊Y⌋₊) (coefficientWeight B) r =
      coefficientScale B * roughResidueSummatory r (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) Y := by
  unfold roughResidueSummatory progressionSum coefficientWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring

theorem hasDerivAt_coefficientModel (c : ℕ → ℝ) (H B : ℕ) {Y : ℝ}
    (hB : 0 < B) (hY : 1 < Y) :
    HasDerivAt (coefficientModel c H B) (coefficientDensity c H B (Real.log Y / B)) Y := by
  have h := (hasDerivAt_logarithmic_model c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) H hY).const_mul
    (coefficientScale B)
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  change HasDerivAt (fun y => coefficientScale B * (y * ∑ j ∈ range (H + 1),
    roughCoefficient c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) j *
      (Real.log y) ^ ((1 / 2 : ℝ) - 1 - j))) _ Y
  simpa only [coefficientDensity, mul_div_cancel₀ _ hB0] using h

open Classical in

theorem coefficientProgression_expansion
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1 / 2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ,
        (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log Y → 9 ≤ Y →
        ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) → ∀ r : (ZMod q)ˣ,
        |progressionSum (Ioc 0 ⌊Y⌋₊) (coefficientWeight B) (r : ZMod q) -
          coefficientModel c H B Y / q.totient| ≤ K * Y * (B : ℝ) ^ (-D) := by
  obtain ⟨c, hc, hcpos, H, K, hK, hbound⟩ := roughResidueSummatory_expansion hSD hSW hM
    (Or.inr rfl : (1 / 2 : ℝ) = 1 / 4 ∨ (1 / 2 : ℝ) = 1 / 2) (by linarith : 0 ≤ D + 1)
  refine ⟨c, hc, hcpos, H, K, hK, ?_⟩
  filter_upwards [hbound, coefficientScale_eventually_le, eventually_gt_atTop 0] with B hboundB hscale hB
  intro Y hY hY9 q _ hq r
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hh := hboundB Y hY hY9 q hq r
  rw [coefficientProgression_eq]
  change |coefficientScale B * _ - coefficientScale B * _ / _| ≤ _
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (coefficientScale_nonneg B)]
  calc
    _ ≤ coefficientScale B * (K * Y * (B : ℝ) ^ (-(D + 1))) :=
      mul_le_mul_of_nonneg_left hh (coefficientScale_nonneg B)
    _ ≤ (B : ℝ) * (K * Y * (B : ℝ) ^ (-(D + 1))) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = _ := by
      have he : (B : ℝ) * (B : ℝ) ^ (-(D + 1)) = (B : ℝ) ^ (-D) := by
        calc
          _ = (B : ℝ) ^ (1 + -(D + 1)) := by rw [Real.rpow_add hB0, Real.rpow_one]
          _ = _ := by congr 1; ring
      calc
        _ = K * Y * ((B : ℝ) * (B : ℝ) ^ (-(D + 1))) := by ring
        _ = _ := by rw [he]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/WeightedCoefficientLaw.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset MeasureTheory
open scoped Topology

open Classical in
theorem finiteCountingFunction_coefficient_residue {q : ℕ}
    (B : ℕ) (r : ZMod q) (Y : ℝ) :
    finiteCountingFunction (fun n => if (n : ZMod q) = r then coefficientWeight B n else 0) Y =
      progressionSum (Ioc 0 ⌊Y⌋₊) (coefficientWeight B) r := by
  unfold finiteCountingFunction progressionSum
  rw [← Ioc_insert_left (Nat.zero_le ⌊Y⌋₊), sum_insert left_notMem_Ioc]
  simp [coefficientWeight]

open Classical in

theorem coefficientProgression_smooth_test
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1 / 2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ a b : ℝ, 9 ≤ a → a ≤ b → (B : ℝ) ^ (89 / 100 : ℝ) ≤ Real.log a →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) → ∀ r : (ZMod q)ˣ,
      ∀ φ φ' : ℝ → ℝ, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t) → ContinuousOn φ' (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, |φ t| ≤ M) → (∀ t ∈ Set.Icc a b, |φ' t| ≤ N) →
      |(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, if (n : ZMod q) = r then φ n * coefficientWeight B n else 0) -
        (∫ t in a..b, φ t * coefficientDensity c H B (Real.log t / B)) / q.totient| ≤
        K * (B : ℝ) ^ (-D) * b * (2 * M + N * (b - a)) := by
  obtain ⟨c, hc, hcpos, H, K, hK, hbound⟩ := coefficientProgression_expansion hSD hSW hM hD
  refine ⟨c, hc, hcpos, H, K, hK, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with B hboundB hB
  intro a b ha hab hloga q _ hq r φ φ' M N hM0 hN hφ hφ' hvalue hderiv
  let w : ℕ → ℝ := fun n => if (n : ZMod q) = r then coefficientWeight B n else 0
  let F : ℝ → ℝ := fun t => coefficientModel c H B t / q.totient
  let F' : ℝ → ℝ := fun t => coefficientDensity c H B (Real.log t / B) / q.totient
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt F (F' t) t :=
    (hasDerivAt_coefficientModel c H B hB (by linarith [ht.1])).div_const _
  have hFc : ContinuousOn F (Set.Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  have hF'c : ContinuousOn F' (Set.Icc a b) := by
    have heq : F' = fun t => coefficientScale B *
        roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) H (Real.log t) / q.totient := by
      funext t
      simp only [F', coefficientDensity, mul_div_cancel₀ _ hB0]
    rw [heq]
    intro t ht
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact ((continuousAt_const.mul ((roughDensityPolynomial_continuousAt c _ _ H hlogt).comp
      (Real.continuousAt_log (by linarith [ht.1] : t ≠ 0)))).div_const _).continuousWithinAt
  have he : ∀ t ∈ Set.Icc a b, |finiteCountingFunction w t - F t| ≤
      (K * (B : ℝ) ^ (-D)) * t := by
    intro t ht
    have hlogt := hloga.trans (Real.log_le_log (by linarith : 0 < a) ht.1)
    simpa only [w, F, finiteCountingFunction_coefficient_residue, mul_right_comm] using
      hboundB t hlogt (ha.trans ht.1) q hq r
  have htest := weighted_counting_error_le w F φ φ' (by linarith) hab
    (mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg B) _)) hM0 hN hφ hφ' hFc hvalue hderiv he
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => hφ t (Set.uIcc_of_le hab ▸ ht))
    (fun t ht => hd t (Set.uIcc_of_le hab ▸ ht))
    (hφ'.intervalIntegrable_of_Icc hab) (hF'c.intervalIntegrable_of_Icc hab)
  rw [← hparts] at htest
  have hsum : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, φ n * w n) =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, if (n : ZMod q) = r then φ n * coefficientWeight B n else 0 := by
    apply sum_congr rfl
    intro n _
    simp only [w, mul_ite, mul_zero]
  rw [hsum] at htest
  have hint : (∫ t in a..b, φ t * F' t) =
      (∫ t in a..b, φ t * coefficientDensity c H B (Real.log t / B)) / q.totient := by
    simp only [F', ← mul_div_assoc, intervalIntegral.integral_div]
  rw [hint] at htest
  exact htest

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem roughSquarefreeWeight_sq (E : Finset ℕ) (z : ℝ) (n : ℕ) :
    roughSquarefreeWeight E z n ^ 2 = roughSquarefreeWeight E (z ^ 2) n := by
  simp only [roughSquarefreeWeight, squarefreeWeight, ArithmeticFunction.coe_mk]
  split_ifs <;> simp [← pow_mul, Nat.mul_comm]

theorem coefficientScale_eq_roughMeanNormalization (B : ℕ) :
    coefficientScale B = roughMeanNormalization B (1 / 2) := by
  norm_num [coefficientScale, roughMeanNormalization]

theorem coefficientScale_sq (B : ℕ) (hB : 1 < B) :
    coefficientScale B ^ 2 =
      (Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 4 : ℝ)) *
        roughMeanNormalization B (1 / 4) := by
  have hR := auxiliaryRatio_pos hB
  have hhalf : (auxiliaryRatio B ^ (1 / 2 : ℝ)) ^ 2 = auxiliaryRatio B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  have hquarter : auxiliaryRatio B ^ (1 / 4 : ℝ) *
      auxiliaryRatio B ^ (1 - 1 / 4 : ℝ) = auxiliaryRatio B := by
    rw [← Real.rpow_add hR]
    norm_num
  simp only [coefficientScale, roughMeanNormalization, mul_pow, hhalf]
  rw [mul_mul_mul_comm, hquarter]
  ring

theorem coefficient_second_moment_factor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop,
      Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 4 : ℝ) ≤
        (B : ℝ) ^ (1 / 4 + ε) := by
  have hsmall : ∀ᶠ B : ℕ in atTop,
      (1000 : ℝ) ^ (3 / 4 : ℝ) * (Real.log B) ^ (3 / 4 : ℝ) /
        (B : ℝ) ^ ε ≤ 1 := by
    have h := ((log_power_div_power_tendsto_zero (3 / 4) hε).const_mul
      ((1000 : ℝ) ^ (3 / 4 : ℝ))).comp tendsto_natCast_atTop_atTop
    simp only [mul_zero] at h
    filter_upwards [h.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with B hB
    simpa [mul_div_assoc] using hB
  filter_upwards [hsmall, eventually_gt_atTop 1] with B hsmallB hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (lt_trans Nat.zero_lt_one hB)
  have hl : 0 < Real.log (auxiliaryCutoff B) := by
    simpa [auxiliaryCutoff, Nat.cast_pow, Real.log_pow] using
      mul_pos (by norm_num : (0 : ℝ) < 1000)
        (Real.log_pos (show (1 : ℝ) < B by exact_mod_cast hB))
  have hr : auxiliaryRatio B = (B : ℝ) / Real.log (auxiliaryCutoff B) := by
    simp [auxiliaryRatio, auxiliaryCutoff, Nat.cast_pow, Real.log_pow]
  have hpow : Real.log (auxiliaryCutoff B) ^ (3 / 4 : ℝ) ≤ (B : ℝ) ^ ε := by
    simp only [auxiliaryCutoff, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000) (Real.log_natCast_nonneg B)]
    exact (div_le_one (Real.rpow_pos_of_pos hB0 ε)).mp hsmallB
  calc
    _ = (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (auxiliaryCutoff B) ^ (3 / 4 : ℝ) := by
      rw [hr, Real.div_rpow hB0.le hl.le]
      have he : Real.log (auxiliaryCutoff B) /
          Real.log (auxiliaryCutoff B) ^ (1 / 4 : ℝ) =
          Real.log (auxiliaryCutoff B) ^ (3 / 4 : ℝ) := by
        calc
          _ = Real.log (auxiliaryCutoff B) ^ (1 : ℝ) /
              Real.log (auxiliaryCutoff B) ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hl]; norm_num
      calc
        _ = (B : ℝ) ^ (1 / 4 : ℝ) *
            (Real.log (auxiliaryCutoff B) / Real.log (auxiliaryCutoff B) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [he]
    _ ≤ (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := (Real.rpow_add hB0 _ _).symm

theorem coefficient_first_moment
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ,
      9 ≤ Y → δ * B ≤ Real.log Y →
      ∑ n ∈ Ioc 0 ⌊Y⌋₊, coefficientWeight B n ≤ C * Y := by
  obtain ⟨C, hC, hbound⟩ := rough_normalized_mean_bound hSD hM hMP (Or.inr rfl) hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with B hboundB
  intro Y hY hlog
  simpa only [coefficientWeight, ← mul_sum, coefficientScale_eq_roughMeanNormalization,
    roughSquarefreeSummatory] using hboundB Y hY hlog

theorem coefficient_second_moment
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : ℝ,
      9 ≤ Y → δ * B ≤ Real.log Y →
      ∑ n ∈ Ioc 0 ⌊Y⌋₊, coefficientWeight B n ^ 2 ≤
        C * Y * (B : ℝ) ^ (1 / 4 + ε) := by
  obtain ⟨C, hC, hbound⟩ := rough_normalized_mean_bound hSD hM hMP (Or.inl rfl) hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, coefficient_second_moment_factor hε, eventually_gt_atTop 1]
    with B hboundB hfactor hB
  intro Y hY hlog
  have hY0 : 0 ≤ Y := by linarith
  calc
    _ = coefficientScale B ^ 2 *
        roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) (1 / 4) Y := by
      simp only [coefficientWeight, mul_pow, roughSquarefreeWeight_sq]
      norm_num [roughSquarefreeSummatory, mul_sum]
    _ = (Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 4 : ℝ)) *
        (roughMeanNormalization B (1 / 4) *
          roughSquarefreeSummatory (Nat.primesLE (auxiliaryCutoff B)) (1 / 4) Y) := by
      rw [coefficientScale_sq B hB, mul_assoc]
    _ ≤ (Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 4 : ℝ)) * (C * Y) :=
      mul_le_mul_of_nonneg_left (hboundB Y hY hlog)
        (mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
          (auxiliaryRatio_pos hB).le _))
    _ ≤ (B : ℝ) ^ (1 / 4 + ε) * (C * Y) :=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg hC hY0)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientDensityBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

theorem auxiliary_half_normalizer_pos (B : ℕ) :
    0 < primeNormalizer (auxiliaryPrimes B) (1/2) := by
  unfold primeNormalizer
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).two_le
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by norm_num; linarith))

theorem coefficientDensity_eq_scaled (c : ℕ → ℝ) (H B : ℕ) {s : ℝ}
    (hB : 0 < B) (hs : 0 < s) :
    coefficientDensity c H B s =
      (coefficientScale B / (primeNormalizer (auxiliaryPrimes B) (1/2)*B))*
        scaledRoughDensity c (1/2) H B s := by
  rw [scaledRoughDensity_eq c (1/2) H B hB hs]
  unfold coefficientDensity
  have hQ := (auxiliary_half_normalizer_pos B).ne'
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp

theorem coefficientDensity_eventually_bounded
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    {δ : ℝ} (hδ : 0 < δ) (H : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ B : ℕ in atTop, ∀ s : ℝ, δ ≤ s →
      |coefficientDensity c H B s| ≤ K := by
  obtain ⟨M,hM0,L,hbound⟩ := scaledRoughDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1/2) hδ H
  let J : ℝ := (4 : ℝ)^(1/2 : ℝ)+1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hquot : ∀ᶠ B : ℕ in atTop,
      |coefficientScale B/(primeNormalizer (auxiliaryPrimes B) (1/2)*B)| ≤ J := by
    have hh := (roughMeanNormalization_quotient_tendsto hM
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)).abs
    have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (1/2 : ℝ)
    have he := hh.eventually (eventually_le_nhds (lt_add_one |(4 : ℝ)^(1/2 : ℝ)|))
    simpa only [← coefficientScale_eq_roughMeanNormalization,abs_of_pos hpos] using he
  refine ⟨J*M,mul_nonneg hJ hM0,?_⟩
  filter_upwards [hbound,hquot,eventually_gt_atTop 0] with B hboundB hquotB hB
  intro s hs
  rw [coefficientDensity_eq_scaled c H B hB (hδ.trans_le hs),abs_mul]
  exact mul_le_mul hquotB (hboundB.1 s hs) (abs_nonneg _) hJ

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientDensityRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem coefficientDensity_bounded_lipschitz
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    {δ : ℝ} (hδ : 0 < δ) (H : ℕ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ᶠ B : ℕ in atTop,
      (∀ s : ℝ, δ ≤ s → |coefficientDensity c H B s| ≤ M) ∧
      (∀ s t : ℝ, δ ≤ s → δ ≤ t →
        |coefficientDensity c H B s-coefficientDensity c H B t| ≤ L*|s-t|) := by
  obtain ⟨M,hM0,L,hbound⟩ := scaledRoughDensity_bounded_lipschitz hM hMP c hc
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1/2) hδ H
  let J : ℝ := (4 : ℝ)^(1/2 : ℝ)+1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hquot : ∀ᶠ B : ℕ in atTop,
      |coefficientScale B/(primeNormalizer (auxiliaryPrimes B) (1/2)*B)| ≤ J := by
    have hh := (roughMeanNormalization_quotient_tendsto hM
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)).abs
    have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (1/2 : ℝ)
    have he := hh.eventually (eventually_le_nhds (lt_add_one |(4 : ℝ)^(1/2 : ℝ)|))
    simpa only [← coefficientScale_eq_roughMeanNormalization,abs_of_pos hpos] using he
  refine ⟨J*M,J*(L : ℝ),mul_nonneg hJ hM0,mul_nonneg hJ L.coe_nonneg,?_⟩
  filter_upwards [hbound,hquot,eventually_gt_atTop 0] with B hboundB hquotB hB
  constructor
  · intro s hs
    rw [coefficientDensity_eq_scaled c H B hB (hδ.trans_le hs),abs_mul]
    exact mul_le_mul hquotB (hboundB.1 s hs) (abs_nonneg _) hJ
  · intro s t hs ht
    rw [coefficientDensity_eq_scaled c H B hB (hδ.trans_le hs),
      coefficientDensity_eq_scaled c H B hB (hδ.trans_le ht),← mul_sub,abs_mul]
    have hh := hboundB.2.dist_le_mul s hs t ht
    rw [Real.dist_eq,Real.dist_eq] at hh
    calc
      _ ≤ J*((L : ℝ)*|s-t|) := mul_le_mul hquotB hh (abs_nonneg _) hJ
      _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/FiniteSamplingComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype A] [DecidableEq A]

theorem finiteSamplingComparison (hMC : FiniteMcDiarmidInput ι A)
    (p : ι → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hpone : ∀ i, ∑ a, p i a = 1)
    (E H : ι → ι → A → A → ℝ)
    (hEsym : ∀ i j a b, E i j a b = E j i b a)
    (hHsym : ∀ i j a b, H i j a b = H j i b a)
    (hEdiag : ∀ i a, E i i a a = 0) (hHdiag : ∀ i a, H i i a a = 0)
    (hdom : ∀ i j a b, |E i j a b| ≤ H i j a b)
    {C q d Q e L u a : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hd : 0 < d) (hQ : 0 < Q) (hgap : C < d) (hu : 0 ≤ u)
    (hL : 0 ≤ L) (ha : 0 < a)
    (hmean : ∀ i b, |siteRowMean p H i b| ≤ C)
    (hsquareH : ∀ i, siteRowSquareMass p H i ≤ q)
    (hsquareE : ∀ i, siteRowSquareMass p E i ≤ q)
    (htest : ∀ g h : ι → A → ℝ, (∀ i b, |g i b| ≤ 1) → (∀ i b, |h i b| ≤ 1) →
      siteTestMean p E g h ≤ (Fintype.card ι : ℝ)*e)
    (hbad : (Fintype.card ι : ℝ)*q/(d-C)^2 < 1)
    (hbound : e + Real.sqrt q + L*((Fintype.card ι : ℝ)*q/(d-C)^2) ≤ u)
    (hcut : u+a < L) (m : ℕ) (hm : 0 < m) :
    finiteExpectation (siteProductMass p)
      (fun x => kernelCutNorm (realizedSiteKernel E x)) ≤
      u+a + samplingError (ι := ι) d Q m +
        Real.sqrt ((C^2+q)*((Fintype.card ι : ℝ)*q/(d-C)^2+
          (Fintype.card ι : ℝ)*q/Q +
          (((2*Fintype.card ι)^m : ℕ) : ℝ)*
            Real.exp (-(a^2*(Fintype.card ι : ℝ))/(8*d^2)))) := by
  let G := SiteKernelGood E H d Q
  have htail (s : ColumnSample (ι := ι) m) :
      finiteProbability (siteProductMass p)
        (fun x => G x ∧ u+a < columnSampleNorm (realizedSiteKernel E x) s) ≤
        Real.exp (-(a^2*(Fintype.card ι : ℝ))/(8*d^2)) := by
    refine (finiteProbability_mono _ (siteProductMass_nonneg p hp) ?_).trans
      (sampledColumn_tail hMC p hp hpone E H hEsym hHsym hEdiag hHdiag hdom
        hC hd hgap hL ha hmean hsquareH hsquareE htest hbad hbound hcut s)
    intro x hx
    exact ⟨hx.1.1,hx.2⟩
  have hsquare : ∀ i, (∑ j, finiteExpectation (siteProductMass p)
      (fun x => H i j (x i) (x j)^2)) ≤ q := by
    intro i
    rw [← siteRowSquareMass_eq_sum_entries p hpone H hHdiag i]
    exact hsquareH i
  have hthreshold : 0 ≤ u+a+samplingError (ι := ι) d Q m := by
    apply add_nonneg (add_nonneg hu ha.le)
    unfold samplingError
    positivity
  have hb := siteKernel_sampling_transfer p hp hpone E H G hdom hHdiag hEsym
    C q d Q (u+a) (Real.exp (-(a^2*(Fintype.card ι : ℝ))/(8*d^2))) m hm hq
    hmean hsquare hthreshold
    (fun x hx i => (sum_le_sum fun j _ => hdom i j (x i) (x j)).trans (hx.1 i))
    (fun _ hx => hx.2) htail
  refine hb.trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (sq_nonneg C) hq)
  exact add_le_add (siteKernelGood_bad_probability p hp hpone E H hEdiag hHdiag
    hgap hQ hmean hsquareH hsquareE) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingErrorBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem samplingError_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (d Q : ℝ) (m : ℕ) :
    samplingError (ι := ι) d Q m =
      2*Real.sqrt (Q/(m : ℝ))+2*m*d/Fintype.card ι := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have he : (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)/m*Q) =
      (Fintype.card ι : ℝ)^2*(Q/m) := by ring
  unfold samplingError
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN.le,add_div]
  field_simp

theorem samplingError_scale_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {B c U K : ℝ} (hB : 1 ≤ B) (hc : 0 < c) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hNlo : c*B^(0.32 : ℝ) ≤ Fintype.card ι)
    (hNhi : (Fintype.card ι : ℝ) ≤ U*B^(0.32 : ℝ))
    (m : ℕ) (hmlo : B^(0.14 : ℝ) ≤ m) (hmhi : (m : ℝ) ≤ 2*B^(0.14 : ℝ)) :
    samplingError (ι := ι) (K*B^(0.07 : ℝ))
      ((Fintype.card ι : ℝ)*B^(-0.20 : ℝ)) m ≤
      2*Real.sqrt (U*(B^(0.12 : ℝ)/B^(0.14 : ℝ))) +
        (4*K/c)*(B^(0.21 : ℝ)/B^(0.32 : ℝ)) := by
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hm : (0 : ℝ) < m := (Real.rpow_pos_of_pos hB0 _).trans_le hmlo
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [samplingError_eq]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (U*B^(0.32 : ℝ)*B^(-0.20 : ℝ))/B^(0.14 : ℝ) := by
        gcongr
      _ = _ := by
        rw [mul_assoc,← Real.rpow_add hB0]
        norm_num
        ring
  · calc
      _ ≤ 2*(2*B^(0.14 : ℝ))*(K*B^(0.07 : ℝ))/(c*B^(0.32 : ℝ)) := by
        gcongr
      _ = _ := by
        have he : B^(0.14 : ℝ)*B^(0.07 : ℝ) = B^(0.21 : ℝ) := by
          rw [← Real.rpow_add hB0]
          norm_num
        field_simp
        nlinarith [he]

theorem sampling_degree_scale_bound {N B C q K U : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hq : 0 ≤ q) (hK : 0 < K) (hN : 0 ≤ N)
    (hNhi : N ≤ U*B^(0.32 : ℝ)) (hgap : 2*C ≤ K*B^(0.07 : ℝ)) :
    N*(q*B^(-0.21 : ℝ))/(K*B^(0.07 : ℝ)-C)^2 ≤
      (4*U*q/K^2)*(B^(0.11 : ℝ)/B^(0.14 : ℝ)) := by
  have hd : 0 < K*B^(0.07 : ℝ) := mul_pos hK (Real.rpow_pos_of_pos hB _)
  have hg : 0 < K*B^(0.07 : ℝ)-C := by linarith
  have hUn : 0 ≤ U*B^(0.32 : ℝ) := hN.trans hNhi
  have hs : (K*B^(0.07 : ℝ))^2/4 ≤ (K*B^(0.07 : ℝ)-C)^2 := by nlinarith
  calc
    _ ≤ (U*B^(0.32 : ℝ))*(q*B^(-0.21 : ℝ))/((K*B^(0.07 : ℝ))^2/4) := by
      gcongr
    _ = _ := by
      have he : B^(0.32 : ℝ)*B^(-0.21 : ℝ) = B^(0.11 : ℝ) := by
        rw [← Real.rpow_add hB]; norm_num
      have he2 : (B^(0.07 : ℝ))^2 = B^(0.14 : ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hB.le]; norm_num
      rw [mul_pow,he2]
      have hn : (U*B^(0.32 : ℝ))*(q*B^(-0.21 : ℝ)) = U*q*B^(0.11 : ℝ) := by
        calc
          _ = U*q*(B^(0.32 : ℝ)*B^(-0.21 : ℝ)) := by ring
          _ = _ := by rw [he]
      rw [hn]
      field_simp

theorem sampling_square_scale_eq {N B q : ℝ} (hN : N ≠ 0) (hB : 0 < B) :
    N*(q*B^(-0.21 : ℝ))/(N*B^(-0.20 : ℝ)) =
      q*(B^(0.20 : ℝ)/B^(0.21 : ℝ)) := by
  rw [Real.rpow_neg hB.le,Real.rpow_neg hB.le]
  field_simp

theorem sampling_error_envelope_tendsto (U K c : ℝ) :
    Tendsto (fun B : ℝ => 2*Real.sqrt (U*(B^(0.12 : ℝ)/B^(0.14 : ℝ)))+
      (4*K/c)*(B^(0.21 : ℝ)/B^(0.32 : ℝ))) atTop (𝓝 0) := by
  have h₁ := ((power_div_power_tendsto_zero (a := (0.12 : ℝ)) (b := (0.14 : ℝ))
    (by norm_num)).const_mul U).sqrt.const_mul 2
  have h₂ := (power_div_power_tendsto_zero (a := (0.21 : ℝ)) (b := (0.32 : ℝ))
    (by norm_num)).const_mul (4*K/c)
  simpa using h₁.add h₂

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingFamilyRate.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem samplingFamily_scale_bound {B c K a : ℝ} {N m : ℕ}
    (hB : 1 ≤ B) (hc : 0 < c) (hK : 0 < K) (hN : 0 < N)
    (hNlo : c*B^(0.32 : ℝ) ≤ N) (hNhi : (2 : ℝ)*N ≤ B)
    (hm : (m : ℝ) ≤ 2*B^(0.14 : ℝ)) :
    (((2*N)^m : ℕ) : ℝ)*Real.exp (-(a^2*(N : ℝ))/(8*(K*B^(0.07 : ℝ))^2)) ≤
      Real.exp (2*(B^(0.14 : ℝ)*Real.log B) -
        (a^2*c/(8*K^2))*B^(0.18 : ℝ)) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hn : (0 : ℝ) < 2*N := by exact_mod_cast (Nat.mul_pos (by omega) hN)
  have hlog : (m : ℝ)*Real.log (2*N) ≤ 2*(B^(0.14 : ℝ)*Real.log B) := by
    have hh := mul_le_mul hm (Real.log_le_log hn hNhi)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega)))
      (by positivity : 0 ≤ 2*B^(0.14 : ℝ))
    convert hh using 1
    ring
  have hquot : (a^2*c/(8*K^2))*B^(0.18 : ℝ) ≤
      (a^2*(N : ℝ))/(8*(K*B^(0.07 : ℝ))^2) := by
    calc
      _ = (a^2*(c*B^(0.32 : ℝ)))/(8*(K*B^(0.07 : ℝ))^2) := by
        have he : (B^(0.07 : ℝ))^2*B^(0.18 : ℝ) = B^(0.32 : ℝ) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul hB0.le,← Real.rpow_add hB0]
          norm_num
        field_simp
        nlinarith [he]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNlo (sq_nonneg a)) (by positivity)
  have he : (((2*N)^m : ℕ) : ℝ) = Real.exp ((m : ℝ)*Real.log (2*N)) := by
    rw [Real.exp_nat_mul,Real.exp_log hn]
    push_cast
    rfl
  rw [he,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [sub_eq_add_neg,neg_div] using sub_le_sub hlog hquot

theorem samplingFamily_envelope_tendsto {c K a : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ha : 0 < a) :
    Tendsto (fun B : ℝ => Real.exp (2*(B^(0.14 : ℝ)*Real.log B) -
      (a^2*c/(8*K^2))*B^(0.18 : ℝ))) atTop (𝓝 0) := by
  have hpos : 0 < a^2*c/(8*K^2) := by positivity
  convert sampling_union_bound_tendsto_zero hpos 2 using 1
  norm_num

theorem sampling_sites_le_scale (U : ℝ) :
    ∀ᶠ B : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ U*B^(0.32 : ℝ) → (2 : ℝ)*N ≤ B := by
  have ht : Tendsto (fun B : ℝ => (2*U)*(B^(0.32 : ℝ)/B^((1 : ℝ)))) atTop (𝓝 0) := by
    simpa using (power_div_power_tendsto_zero (a := (0.32 : ℝ)) (b := 1)
      (by norm_num)).const_mul (2*U)
  have hh := ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hh,eventually_gt_atTop (0 : ℝ)] with B hlim hB
  intro N hN
  rw [Real.rpow_one] at hlim
  have he : 2*U*B^(0.32 : ℝ) < B := by
    rw [← mul_div_assoc] at hlim
    have h := (div_lt_iff₀ hB).mp hlim
    simpa using h
  nlinarith

theorem sampling_sample_size {B : ℝ} (hB : 1 ≤ B) :
    0 < ⌈B^(0.14 : ℝ)⌉₊ ∧
      B^(0.14 : ℝ) ≤ (⌈B^(0.14 : ℝ)⌉₊ : ℝ) ∧
      (⌈B^(0.14 : ℝ)⌉₊ : ℝ) ≤ 2*B^(0.14 : ℝ) := by
  have hp : 0 < B^(0.14 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _
  have hone : 1 ≤ B^(0.14 : ℝ) := Real.one_le_rpow hB (by norm_num)
  exact ⟨Nat.ceil_pos.mpr hp,Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one hp.le]⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingRateEnvelope.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

noncomputable def samplingDegreeEnvelope (U q K B : ℝ) : ℝ :=
  (4*U*q/K^2)*(B^(0.11 : ℝ)/B^(0.14 : ℝ))

noncomputable def samplingSquareEnvelope (q B : ℝ) : ℝ :=
  q*(B^(0.20 : ℝ)/B^(0.21 : ℝ))

noncomputable def samplingEntropyEnvelope (c K a B : ℝ) : ℝ :=
  Real.exp (2*(B^(0.14 : ℝ)*Real.log B) - (a^2*c/(8*K^2))*B^(0.18 : ℝ))

noncomputable def samplingRateEnvelope (C q c U K a B : ℝ) : ℝ :=
  2*Real.sqrt (U*(B^(0.12 : ℝ)/B^(0.14 : ℝ))) +
    (4*K/c)*(B^(0.21 : ℝ)/B^(0.32 : ℝ)) +
    Real.sqrt ((C^2+q*B^(-0.21 : ℝ))*(samplingDegreeEnvelope U q K B +
      samplingSquareEnvelope q B + samplingEntropyEnvelope c K a B))

theorem samplingDegreeEnvelope_tendsto (U q K : ℝ) :
    Tendsto (samplingDegreeEnvelope U q K) atTop (𝓝 0) := by
  unfold samplingDegreeEnvelope
  simpa only [mul_zero] using
    (power_div_power_tendsto_zero (a := (0.11 : ℝ)) (b := (0.14 : ℝ))
      (by norm_num)).const_mul (4*U*q/K^2)

theorem samplingSquareEnvelope_tendsto (q : ℝ) :
    Tendsto (samplingSquareEnvelope q) atTop (𝓝 0) := by
  unfold samplingSquareEnvelope
  simpa only [mul_zero] using
    (power_div_power_tendsto_zero (a := (0.20 : ℝ)) (b := (0.21 : ℝ))
      (by norm_num)).const_mul q

theorem samplingRateEnvelope_tendsto (C q U : ℝ) {c K a : ℝ}
    (hc : 0 < c) (hK : 0 < K) (ha : 0 < a) :
    Tendsto (samplingRateEnvelope C q c U K a) atTop (𝓝 0) := by
  unfold samplingRateEnvelope samplingEntropyEnvelope
  have hq : Tendsto (fun B : ℝ => C^2+q*B^(-0.21 : ℝ)) atTop (𝓝 (C^2)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.21)).const_mul q)
  have hp := ((samplingDegreeEnvelope_tendsto U q K).add
    (samplingSquareEnvelope_tendsto q)).add (samplingFamily_envelope_tendsto hc hK ha)
  have hs := (hq.mul hp).sqrt
  simpa only [mul_zero,Real.sqrt_zero,add_zero,samplingEntropyEnvelope] using
    (sampling_error_envelope_tendsto U K c).add hs

theorem sampling_parameters_eventually (C q U L : ℝ) {K ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, 1 ≤ B ∧ 2*C ≤ K*B^(0.07 : ℝ) ∧
      samplingDegreeEnvelope U q K B < 1 ∧
      Real.sqrt (q*B^(-0.21 : ℝ))+L*samplingDegreeEnvelope U q K B ≤ ε := by
  have hd : Tendsto (fun B : ℝ => K*B^(0.07 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hK
  have hm : Tendsto (fun B : ℝ => Real.sqrt (q*B^(-0.21 : ℝ))+
      L*samplingDegreeEnvelope U q K B) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.21)).const_mul q).sqrt
    simpa using hh.add ((samplingDegreeEnvelope_tendsto U q K).const_mul L)
  filter_upwards [eventually_ge_atTop (1 : ℝ),hd.eventually_ge_atTop (2*C),
    (samplingDegreeEnvelope_tendsto U q K).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    hm.eventually (eventually_lt_nhds hε)] with B hB hd hb hm
  exact ⟨hB,hd,hb,hm.le⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ScaledSamplingComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical PublishedInputs

theorem scaledSamplingComparison {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A] [DecidableEq A]
    (hMC : FiniteMcDiarmidInput ι A)
    (p : ι → A → ℝ) (hp : ∀ i b, 0 ≤ p i b) (hpone : ∀ i, ∑ b, p i b = 1)
    (E H : ι → ι → A → A → ℝ)
    (hEsym : ∀ i j b z, E i j b z = E j i z b)
    (hHsym : ∀ i j b z, H i j b z = H j i z b)
    (hEdiag : ∀ i b, E i i b b = 0) (hHdiag : ∀ i b, H i i b b = 0)
    (hdom : ∀ i j b z, |E i j b z| ≤ H i j b z)
    {B C q c U K e L u a : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hc : 0 < c) (hU : 0 ≤ U) (hK : 0 < K) (hu : 0 ≤ u) (hL : 0 ≤ L) (ha : 0 < a)
    (hNlo : c*B^(0.32 : ℝ) ≤ Fintype.card ι)
    (hNhi : (Fintype.card ι : ℝ) ≤ U*B^(0.32 : ℝ))
    (hNsmall : (2 : ℝ)*Fintype.card ι ≤ B)
    (hgap : 2*C ≤ K*B^(0.07 : ℝ))
    (hbad : samplingDegreeEnvelope U q K B < 1)
    (hbound : e+Real.sqrt (q*B^(-0.21 : ℝ))+L*samplingDegreeEnvelope U q K B ≤ u)
    (hcut : u+a < L)
    (hmean : ∀ i b, |siteRowMean p H i b| ≤ C)
    (hsquareH : ∀ i, siteRowSquareMass p H i ≤ q*B^(-0.21 : ℝ))
    (hsquareE : ∀ i, siteRowSquareMass p E i ≤ q*B^(-0.21 : ℝ))
    (htest : ∀ g h : ι → A → ℝ, (∀ i b, |g i b| ≤ 1) → (∀ i b, |h i b| ≤ 1) →
      siteTestMean p E g h ≤ (Fintype.card ι : ℝ)*e) :
    finiteExpectation (siteProductMass p) (fun x => kernelCutNorm (realizedSiteKernel E x)) ≤
      u+a+samplingRateEnvelope C q c U K a B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hd : 0 < K*B^(0.07 : ℝ) := by positivity
  have hg : C < K*B^(0.07 : ℝ) := by linarith
  have hb := sampling_degree_scale_bound hB0 hC hq hK hN.le hNhi hgap
  change _ ≤ samplingDegreeEnvelope U q K B at hb
  have hq0 : 0 ≤ q*B^(-0.21 : ℝ) := by positivity
  have hm := sampling_sample_size hB
  have hs := finiteSamplingComparison hMC p hp hpone E H hEsym hHsym hEdiag hHdiag hdom
    hC hq0 hd (by positivity : 0 < (Fintype.card ι : ℝ)*B^(-0.20 : ℝ)) hg hu hL ha
    hmean hsquareH hsquareE htest (hb.trans_lt hbad)
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hL)).trans hbound) hcut
    ⌈B^(0.14 : ℝ)⌉₊ hm.1
  have hsamp := samplingError_scale_bound hB hc hU hK.le hNlo hNhi
    ⌈B^(0.14 : ℝ)⌉₊ hm.2.1 hm.2.2
  have hfamily := samplingFamily_scale_bound (a := a) hB hc hK Fintype.card_pos
    hNlo hNsmall hm.2.2
  have hsquare : (Fintype.card ι : ℝ)*(q*B^(-0.21 : ℝ))/
      ((Fintype.card ι : ℝ)*B^(-0.20 : ℝ)) = samplingSquareEnvelope q B :=
    sampling_square_scale_eq hN.ne' hB0
  have htail := add_le_add (add_le_add hb hsquare.le) hfamily
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htail
    (add_nonneg (sq_nonneg C) hq0))
  unfold samplingRateEnvelope samplingEntropyEnvelope
  linarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SamplingComparisonLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter Classical PublishedInputs
open scoped Topology


theorem samplingComparison_eventually {C q c U e ε : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hc : 0 < c) (hU : 0 ≤ U)
    (he : 0 ≤ e) (hε : 0 < ε) :
    ∀ᶠ B : ℝ in atTop,
    ∀ (ι A : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A] [DecidableEq A],
    FiniteMcDiarmidInput ι A →
    ∀ (p : ι → A → ℝ), (∀ i b, 0 ≤ p i b) → (∀ i, ∑ b, p i b = 1) →
    ∀ (E H : ι → ι → A → A → ℝ),
    (∀ i j b z, E i j b z = E j i z b) →
    (∀ i j b z, H i j b z = H j i z b) →
    (∀ i b, E i i b b = 0) → (∀ i b, H i i b b = 0) →
    (∀ i j b z, |E i j b z| ≤ H i j b z) →
    c*B^(0.32 : ℝ) ≤ Fintype.card ι →
    (Fintype.card ι : ℝ) ≤ U*B^(0.32 : ℝ) →
    (∀ i b, |siteRowMean p H i b| ≤ C) →
    (∀ i, siteRowSquareMass p H i ≤ q*B^(-0.21 : ℝ)) →
    (∀ i, siteRowSquareMass p E i ≤ q*B^(-0.21 : ℝ)) →
    (∀ g h : ι → A → ℝ, (∀ i b, |g i b| ≤ 1) → (∀ i b, |h i b| ≤ 1) →
      siteTestMean p E g h ≤ (Fintype.card ι : ℝ)*e) →
    finiteExpectation (siteProductMass p) (fun x => kernelCutNorm (realizedSiteKernel E x)) ≤ e+ε := by
  let a := ε/4
  let L := e+ε+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hp := sampling_parameters_eventually C q U L (K := 1) (by norm_num) ha
  have hr := (samplingRateEnvelope_tendsto C q U hc (K := 1) (by norm_num) ha).eventually
    (eventually_lt_nhds (half_pos hε))
  filter_upwards [hp,hr,sampling_sites_le_scale U] with B hparams herr hsmall
  intro ι A _ _ _ _ _ hMC p hp hpone E H hEsym hHsym hEd hHd hdom hNlo hNhi hm hsH hsE ht
  have hb := scaledSamplingComparison hMC p hp hpone E H hEsym hHsym hEd hHd hdom
    hparams.1 hC hq hc hU (K := 1) (by norm_num)
    (u := e+a) (by linarith) hL ha hNlo hNhi (hsmall _ hNhi)
    hparams.2.1 hparams.2.2.1
    (by linarith [hparams.2.2.2])
    (by dsimp only [L,a]; linarith) hm hsH hsE ht
  dsimp only [a] at hb herr
  linarith

end JointDickman

end OAI

end
