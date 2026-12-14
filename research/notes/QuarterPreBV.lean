import QuarterSwap
namespace QuarterFifth
open Finset Filter OAI.LargePrimeGaps
open GoldbachRoughFifth hiding centralPrimes hits small_prime_not_dvd_target hits_eq_coprime
  progression centralSieve centralSieve_multSum centralSieve_siftedSum bvAPMass_central_eq
  centralSieve_rem_bv finite_lower_for_central explicit_central_prime_distribution
  explicit_centralSieve_siftedSum_le_count
open ExplicitRoughFifth hiding centralLength centralLength_ratio explicitConstant exists_parameter
  exp_cancel_sieveFactor count_lower
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open scoped Topology


namespace Recovery





theorem preliminary_BV (K : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      ∀ Q : Finset ℕ, ∀ keep : ℕ → ℕ → Prop, ∀ _ : DecidableRel keep,
      let D := levelFor exponent N
      let T := (Icc 1 (K*D)).filter (fun d => d ∣ GoldbachRoughFifth.primorial N)
      (∑ q ∈ Q, |∑ e ∈ T with keep q e, firstSign D q e.primeFactors *
        (QuarterFifth.centralSieve N he).rem e|) ≤ E * N / (Real.log N)^2 := by
  let a : ℝ := 0.49999999
  let b : ℝ := 0.499999995
  have h1 : exponent/5 < a := by norm_num [a,exponent]
  have h2 : 0 < b-a := by norm_num [a,b]
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(b-a)) atTop atTop :=
    (tendsto_rpow_atTop h2).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨E,hE,hd⟩ := QuarterFifth.explicit_central_prime_distribution b
    (by norm_num [b]) (by norm_num [b]) 2 (by norm_num)
  refine ⟨E,hE,?_⟩
  filter_upwards [hd,ht.eventually_ge_atTop (K:ℝ),
    eventually_level_le (show 0 ≤ exponent by norm_num [exponent]) h1,
    eventually_ge_atTop 6] with N hd hk hl hn he Q keep inst
  let Y := K * levelFor exponent N
  have hy : (Y : ℝ) ≤ (N:ℝ)^b := by
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold Y
    rw [Nat.cast_mul]
    refine (mul_le_mul hk hl (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hp,sub_add_cancel]
  have h := hd Y (GoldbachRoughFifth.primorial N) hy (primorial_coprime N).symm
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  refine (preliminary_cost Q _ _ _ keep).trans ?_
  simpa only [QuarterFifth.centralSieve_rem_bv hn he] using h
end Recovery
end QuarterFifth
#print axioms QuarterFifth.Recovery.preliminary_BV
