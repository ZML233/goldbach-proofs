import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeIndicatorViolations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeIndicatorRegularity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

theorem bernoulli_prefix_violation_sum (B L : ℕ) (q : ℕ → ℝ) (τ s : ℝ) {D : ℝ}
    (hP : 6 ≤ auxiliaryCutoff B) (hD : 0 ≤ D)
    (hq : ∀ p ∈ auxiliaryPrimes B, 0 ≤ q p ∧ q p ≤ 1)
    (herr : (∑ p ∈ auxiliaryPrimes B, |q p - (1 / 2 : ℝ) / p|) ≤ D)
    (hs : 0 < s) (he : Real.exp s ≤ 2) (hen : Real.exp (-s) ≤ 2) :
    (∑ S ∈ (auxiliaryPrimes B).powerset,
      prefixViolationMass B L τ S (bernoulliSubsetMass (auxiliaryPrimes B) q S)) ≤
        Real.exp D * prefixGridError B L 4 τ s := by
  classical
  unfold prefixViolationMass
  rw [sum_comm]
  unfold prefixGridError
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simp only [sum_add_distrib, mul_add]
  exact add_le_add (bernoulli_prefix_lower_bound B q ((i : ℝ) / L) τ s hP hD hq herr hs hen)
    (bernoulli_prefix_upper_bound B q ((i : ℝ) / L) τ s hP hD hq herr hs he)

theorem bernoulli_tail_violation_sum (B : ℕ) (q : ℕ → ℝ) (C : ℝ) {D : ℝ}
    (hP : 6 ≤ auxiliaryCutoff B) (hD : 0 ≤ D)
    (hlog : 1 ≤ Real.log (auxiliaryCutoff B)) (hC : 0 ≤ C)
    (hq : ∀ p ∈ auxiliaryPrimes B, 0 ≤ q p ∧ q p ≤ 1)
    (herr : (∑ p ∈ auxiliaryPrimes B, |q p - (1 / 2 : ℝ) / p|) ≤ D) :
    (∑ S ∈ (auxiliaryPrimes B).powerset,
      tailViolationMass B C S (bernoulliSubsetMass (auxiliaryPrimes B) q S)) ≤
        Real.exp D * (∑ i ∈ activeTailIndices B, tailChernoffFactor B i 4 C) := by
  classical
  simp_rw [tailViolationMass_eq_restricted _ _ hC hlog]
  rw [sum_comm, mul_sum]
  exact sum_le_sum (fun i _ => bernoulli_tail_violation_bound B i q C hP hD hq herr)

open Classical in
noncomputable def primeRegularityFailureProbability (B L : ℕ) (τ C : ℝ) (q : ℕ → ℝ) : ℝ :=
  ∑ S ∈ (auxiliaryPrimes B).powerset,
    if RegularPrimeSet B L τ C S then 0 else bernoulliSubsetMass (auxiliaryPrimes B) q S

theorem bernoulli_regularity_failure_bound (B L : ℕ) (q : ℕ → ℝ) (τ s C : ℝ) {D : ℝ}
    (hP : 6 ≤ auxiliaryCutoff B) (hD : 0 ≤ D)
    (hlog : 1 ≤ Real.log (auxiliaryCutoff B)) (hC : 0 ≤ C)
    (hq : ∀ p ∈ auxiliaryPrimes B, 0 ≤ q p ∧ q p ≤ 1)
    (herr : (∑ p ∈ auxiliaryPrimes B, |q p - (1 / 2 : ℝ) / p|) ≤ D)
    (hs : 0 < s) (he : Real.exp s ≤ 2) (hen : Real.exp (-s) ≤ 2) :
    primeRegularityFailureProbability B L τ C q ≤
      Real.exp D * (prefixGridError B L 4 τ s +
        ∑ i ∈ activeTailIndices B, tailChernoffFactor B i 4 C) := by
  classical
  have hpoint : primeRegularityFailureProbability B L τ C q ≤
      (∑ S ∈ (auxiliaryPrimes B).powerset,
        prefixViolationMass B L τ S (bernoulliSubsetMass (auxiliaryPrimes B) q S)) +
      (∑ S ∈ (auxiliaryPrimes B).powerset,
        tailViolationMass B C S (bernoulliSubsetMass (auxiliaryPrimes B) q S)) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    have hw := bernoulliSubsetMass_nonneg (mem_powerset.mp hS) hq
    split_ifs with hreg
    · exact add_nonneg (prefixViolationMass_nonneg B L τ S hw) (tailViolationMass_nonneg B C S hw)
    · exact regularity_failure_union_bound S hC hlog hw hreg
  have hp := bernoulli_prefix_violation_sum B L q τ s hP hD hq herr hs he hen
  have ht := bernoulli_tail_violation_sum B q C hP hD hlog hC hq herr
  simpa only [mul_add] using hpoint.trans (add_le_add hp ht)


theorem independent_prime_regularity_loss
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (q : ℕ → ℝ) (C : ℝ), 0 ≤ C →
          (∀ p ∈ auxiliaryPrimes B, 0 ≤ q p ∧ q p ≤ 1) →
          (∑ p ∈ auxiliaryPrimes B, |q p - (1 / 2 : ℝ) / p|) ≤ D →
          primeRegularityFailureProbability B L τ C q ≤
            K * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨Dt, hDt, htail⟩ := actual_tail_chernoff_sum hM (by norm_num : (0 : ℝ) < 4) (by norm_num)
  let K := Real.exp D * (Dt + 1)
  refine ⟨K, mul_pos (Real.exp_pos _) (by linarith only [hDt]), ?_⟩
  intro L τ hL hτ
  obtain ⟨s, hs, _hs1, he, hen, hprefix⟩ := prefixGridError_tendsto hM hτ
  refine ⟨fun B => prefixGridError B L 4 τ s, fun B => prefixGridError_nonneg ..,
    hprefix L 4 hL (by norm_num) (by norm_num), ?_⟩
  have hloglarge : ∀ᶠ B : ℕ in atTop, 1 ≤ Real.log (auxiliaryCutoff B) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp auxiliaryCutoff_tendsto)).eventually_ge_atTop 1
  filter_upwards [htail, hloglarge, auxiliaryCutoff_tendsto.eventually_ge_atTop 6] with B ht hlog hP
  intro q C hC hq herr
  have hb := bernoulli_regularity_failure_bound B L q τ s C hP hD hlog hC hq herr hs he hen
  have ht' := ht (activeTailIndices B) C (fun i hi => (mem_filter.mp hi).2.le)
  have hbase := prefixGridError_nonneg B L 4 τ s
  have hexp := (Real.exp_pos (-(1 / 10 : ℝ) * C)).le
  calc
    _ ≤ Real.exp D * (prefixGridError B L 4 τ s + Dt * Real.exp (-(1 / 10 : ℝ) * C)) :=
      hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right ht' _) (Real.exp_pos _).le)
    _ ≤ K * (prefixGridError B L 4 τ s + Real.exp (-(1 / 10 : ℝ) * C)) := by
      dsimp only [K]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos D).le
      nlinarith only [mul_nonneg hDt.le hbase, hexp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/ConditionalPrimeParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology

noncomputable def remainingPrimeParameter (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then 0 else 1 / (2 * (p : ℝ) - 1)

theorem remainingPrimeParameter_mem_Icc (S : Finset ℕ) {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ remainingPrimeParameter S p ∧ remainingPrimeParameter S p ≤ 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold remainingPrimeParameter
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨div_nonneg (by norm_num) (by linarith), ?_⟩
    exact (div_le_one (by linarith : 0 < 2 * (p : ℝ) - 1)).mpr (by linarith)

theorem unselected_parameter_error {p : ℕ} (hp : 2 ≤ p) :
    |1 / (2 * (p : ℝ) - 1) - (1 / 2 : ℝ) / p| ≤ 1 / (p : ℝ)^2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hd : 0 < 2 * (p : ℝ) - 1 := by linarith
  have heq : 1 / (2 * (p : ℝ) - 1) - (1 / 2 : ℝ) / p =
      1 / (2 * (p : ℝ) * (2 * p - 1)) := by
    field_simp
    ring
  rw [heq, abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (p : ℝ)^2)
  nlinarith only [hp']

theorem remaining_parameter_total_error {P S : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hS : S ⊆ P) :
    (∑ p ∈ P, |remainingPrimeParameter S p - (1 / 2 : ℝ) / p|) ≤
      1 + ∑ p ∈ S, 1 / (p : ℝ) := by
  classical
  have hpoint (p : ℕ) (hp : p ∈ P) :
      |remainingPrimeParameter S p - (1 / 2 : ℝ) / p| ≤
        1 / (p : ℝ)^2 + if p ∈ S then 1 / (p : ℝ) else 0 := by
    by_cases hs : p ∈ S
    · have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
      simp only [remainingPrimeParameter, hs, ite_true, zero_sub, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) / p)]
      have hh : (1 / 2 : ℝ) / p ≤ 1 / (p : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hp0.le
      linarith [show (0 : ℝ) ≤ 1 / (p : ℝ)^2 by positivity]
    · simpa only [remainingPrimeParameter, hs, ite_false, add_zero] using
        unselected_parameter_error (hP p hp).two_le
  have hsum := sum_le_sum hpoint
  have heq : P.filter (fun p => p ∈ S) = S := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have hsq : (∑ p ∈ P, 1 / (p : ℝ)^2) ≤ 1 := by
    simpa using sum_reciprocal_square_tail P (by norm_num : (1 : ℕ) ≠ 0) (fun p hp => (hP p hp).one_lt)
  rw [sum_add_distrib, ← sum_filter, heq] at hsum
  exact hsum.trans (add_le_add_left hsq _)


theorem auxiliary_selected_reciprocal_sum_small {κ : ℝ} (_hκ : 0 < κ) :
    ∀ᶠ B : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ auxiliaryPrimes B →
      (∏ p ∈ S, p : ℕ) ≤ Real.exp (κ * B) → (∑ p ∈ S, 1 / (p : ℝ)) ≤ 1 := by
  have ht : Tendsto (fun B : ℕ => (κ / Real.log 2) *
      ((B : ℝ) / (auxiliaryCutoff B : ℝ))) atTop (𝓝 0) := by
    have hp := ((polynomial_div_primeCutoff_tendsto_zero (k := 1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (κ / Real.log 2)
    simpa only [Function.comp_def, auxiliaryCutoff, Nat.cast_pow, pow_one, mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP0 : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (S.card : ℝ) ≤ κ * B / Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    refine (selectedPrime_card_log_bound S hprime).trans ?_
    have hn0 : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  calc
    _ ≤ ∑ _p ∈ S, 1 / (auxiliaryCutoff B : ℝ) := sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le hP0 (mem_filter.mp (hS hp)).2.le)
    _ = (S.card : ℝ) / auxiliaryCutoff B := by simp [div_eq_mul_inv]
    _ ≤ (κ * B / Real.log 2) / auxiliaryCutoff B := div_le_div_of_nonneg_right hcard hP0.le
    _ = (κ / Real.log 2) * ((B : ℝ) / (auxiliaryCutoff B : ℝ)) := by ring
    _ ≤ 1 := hsmall.le


theorem remaining_prime_regularity_loss
    (hM : PublishedInputs.PrimeReciprocalMertensInput) {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ ε : ℕ → ℝ, (∀ B, 0 ≤ ε B) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ B : ℕ in atTop, ∀ (S : Finset ℕ) (C : ℝ), 0 ≤ C → S ⊆ auxiliaryPrimes B →
          (∏ p ∈ S, p : ℕ) ≤ Real.exp (κ * B) →
          primeRegularityFailureProbability B L τ C (remainingPrimeParameter S) ≤
            K * (ε B + Real.exp (-(1 / 10 : ℝ) * C)) := by
  obtain ⟨K, hK, hbound⟩ := independent_prime_regularity_loss hM (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨K, hK, ?_⟩
  intro L τ hL hτ
  obtain ⟨ε, hε, hlim, hevent⟩ := hbound L τ hL hτ
  refine ⟨ε, hε, hlim, ?_⟩
  filter_upwards [hevent, auxiliary_selected_reciprocal_sum_small hκ] with B hB hsmall
  intro S C hC hS hn
  have hprime : ∀ p ∈ auxiliaryPrimes B, p.Prime :=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  apply hB (remainingPrimeParameter S) C hC
  · exact fun p hp => remainingPrimeParameter_mem_Icc S (hprime p hp).two_le
  · exact (remaining_parameter_total_error hprime hS).trans (by linarith only [hsmall S hS hn])

end JointDickman

end OAI

end
