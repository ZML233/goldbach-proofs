import QuarterCap
namespace QuarterFifth.Recovery
open Filter Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open ExplicitRoughFifth

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem gamma511 : 1.779 < Real.exp Real.eulerMascheroniConstant := by
  have hg := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 511
  have hh : (6.81455 : ℝ) < harmonic 511 := by norm_num
  rw [Real.eulerMascheroniSeq,show ((511:ℕ):ℝ)+1 = 2^9 by norm_num,Real.log_pow] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have h := Real.log_div_le_sum_range_add (x := 779/2779) (by norm_num) (by norm_num) 6
  rw [show (1+(779/2779:ℝ))/(1-779/2779) = 1.779 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mp
  rw [show (1.779:ℝ) = 1779/1000 by norm_num]
  linarith only [h,hg,hh,Real.log_two_lt_d9]

theorem factor511 : 0.577057788 < ExactRoughFifth.sieveFactor exponent := by
  have h := mul_lt_mul_of_pos_right gamma511 (show 0 < 2 * QuarterFifth.explicitConstant exponent by
    linarith [coefficient])
  have hc := coefficient
  have he : 5 * ExactRoughFifth.sieveFactor exponent =
      Real.exp Real.eulerMascheroniConstant * (2 * QuarterFifth.explicitConstant exponent) := by
    unfold QuarterFifth.explicitConstant ExactRoughFifth.sieveFactor
    have hx : 0 < exponent := by norm_num [exponent]
    field_simp
    ring
  linarith only [he,h,hc]


theorem budget511 :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      budget (QuarterFifth.centralSieve N he) (levelFor exponent N) ≤
        0.422942212 * canonical (QuarterFifth.centralSieve N he) 1 := by
  let ρ := ExactRoughFifth.sieveFactor exponent - 0.577057788
  have hr : 0 < ρ := sub_pos.mpr factor511
  have hros := (levelFor_tendsto (show 0 < exponent by norm_num [exponent])).eventually
    (ExactRoughFifth.rosser_main_eventually (by norm_num [exponent] : 2 ≤ exponent)
      (by norm_num [exponent]) hr)
  filter_upwards [hros,cutoff_tendsto.eventually_ge_atTop 2,eventually_ge_atTop 6]
    with N h hc hn he
  have hm := h N (cutoff N) he (ceil_level N (by norm_num [exponent])).symm hc (cutoff_support N)
  rw [show ExactRoughFifth.sieveFactor exponent - ρ = 0.577057788 by unfold ρ; ring] at hm
  let S := QuarterFifth.centralSieve N he
  have hp : 0 < S.totalMass := by
    change 0 < ((3*N/4 : ℕ) : ℝ) - (((N-1)/4 : ℕ) : ℝ)
    exact sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  change 0.577057788 * GoldbachRoughFifth.sieveDensity N ≤
    S.mainSum (lowerRosserWeight S.prodPrimes (levelFor exponent N)) at hm
  unfold budget
  rw [central_one]
  change S.totalMass * GoldbachRoughFifth.sieveDensity N -
    S.totalMass * S.mainSum (lowerRosserWeight S.prodPrimes (levelFor exponent N)) ≤
    0.422942212 * (S.totalMass * GoldbachRoughFifth.sieveDensity N)
  linarith only [mul_le_mul_of_nonneg_left hm hp.le]
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.budget511
