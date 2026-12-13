import QuarterTwoBand
namespace QuarterFifth.Recovery
open Filter Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open ExplicitRoughFifth

set_option maxHeartbeats 2000000 in
theorem gamma_lo : 1.768 < Real.exp Real.eulerMascheroniConstant := by
  have hg := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 127
  have hh : (5.425 : ℝ) < harmonic 127 := by norm_num
  rw [Real.eulerMascheroniSeq,show ((127:ℕ):ℝ)+1 = 2^7 by norm_num,Real.log_pow] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have h := Real.log_div_le_sum_range_add (x := 48/173) (by norm_num) (by norm_num) 6
  rw [show (1+(48/173:ℝ))/(1-48/173) = 1.768 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mp
  rw [show (1.768:ℝ) = 221/125 by norm_num]
  linarith only [h,hg,hh,Real.log_two_lt_d9]

theorem factor_lo : 0.573489696 < ExactRoughFifth.sieveFactor exponent := by
  have h := mul_lt_mul_of_pos_right gamma_lo (show 0 < 2 * QuarterFifth.explicitConstant exponent by
    linarith [coefficient])
  have hc := coefficient
  have he : 5 * ExactRoughFifth.sieveFactor exponent =
      Real.exp Real.eulerMascheroniConstant * (2 * QuarterFifth.explicitConstant exponent) := by
    unfold QuarterFifth.explicitConstant ExactRoughFifth.sieveFactor
    have hx : 0 < exponent := by norm_num [exponent]
    field_simp
    ring
  linarith only [he,h,hc]

noncomputable def budget (S : BoundingSieve) (D : ℕ) : ℝ :=
  canonical S 1 - S.totalMass * S.mainSum (lowerRosserWeight S.prodPrimes D)

theorem budget_cap :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      budget (QuarterFifth.centralSieve N he) (levelFor exponent N) ≤
        0.426510304 * canonical (QuarterFifth.centralSieve N he) 1 := by
  let ρ := ExactRoughFifth.sieveFactor exponent - 0.573489696
  have hr : 0 < ρ := sub_pos.mpr factor_lo
  have hros := (levelFor_tendsto (show 0 < exponent by norm_num [exponent])).eventually
    (ExactRoughFifth.rosser_main_eventually (by norm_num [exponent] : 2 ≤ exponent)
      (by norm_num [exponent]) hr)
  filter_upwards [hros,cutoff_tendsto.eventually_ge_atTop 2,eventually_ge_atTop 6]
    with N h hc hn he
  have hm := h N (cutoff N) he (ceil_level N (by norm_num [exponent])).symm hc (cutoff_support N)
  rw [show ExactRoughFifth.sieveFactor exponent - ρ = 0.573489696 by unfold ρ; ring] at hm
  let S := QuarterFifth.centralSieve N he
  have hp : 0 < S.totalMass := by
    change 0 < ((3*N/4 : ℕ) : ℝ) - (((N-1)/4 : ℕ) : ℝ)
    exact sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  change 0.573489696 * GoldbachRoughFifth.sieveDensity N ≤
    S.mainSum (lowerRosserWeight S.prodPrimes (levelFor exponent N)) at hm
  unfold budget
  rw [central_one]
  change S.totalMass * GoldbachRoughFifth.sieveDensity N -
    S.totalMass * S.mainSum (lowerRosserWeight S.prodPrimes (levelFor exponent N)) ≤
    0.426510304 * (S.totalMass * GoldbachRoughFifth.sieveDensity N)
  linarith only [mul_le_mul_of_nonneg_left hm hp.le]
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.budget_cap
