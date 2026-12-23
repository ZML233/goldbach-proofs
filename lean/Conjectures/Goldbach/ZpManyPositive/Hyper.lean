import Mathlib

namespace ZpMass
open Finset Filter
noncomputable section

def hyper (Y : ℕ) : ℝ :=
  ∑ a ∈ (Nat.sqrt Y).primesLE, ∑ b ∈ (Y/a).primesLE,
    Real.log (a : ℝ) * Real.log (b : ℝ)

/- The count of multiples below is adapted from CentralSelberg.weighted_harmonic
and CentralSelberg.prime_log_mass in Conjectures.Goldbach.CentralPositiveDensity.
We keep the integer quotients and restrict the primes to the square-root range. -/
private lemma log_multiples (Y : ℕ) :
    (∑ a ∈ (Nat.sqrt Y).primesLE, ((Y / a : ℕ) : ℝ) * Real.log a) ≤
      (Y : ℝ) * Real.log Y := by
  calc
    _ = ∑ a ∈ (Nat.sqrt Y).primesLE, ∑ m ∈ Ioc 0 Y,
          if a ∣ m then Real.log a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ m ∈ Ioc 0 Y, ∑ a ∈ (Nat.sqrt Y).primesLE,
          if a ∣ m then Real.log a else 0 := sum_comm
    _ ≤ ∑ _m ∈ Ioc 0 Y, Real.log Y := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm0, hmY⟩ := mem_Ioc.mp hm
      rw [← sum_filter]
      have hsub : ((Nat.sqrt Y).primesLE.filter (· ∣ m)) ⊆ m.primeFactors := by
        intro a ha
        obtain ⟨ha, ham⟩ := mem_filter.mp ha
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE ha, ham, hm0.ne'⟩
      calc
        _ ≤ ∑ a ∈ m.primeFactors, Real.log a := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro a ha _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).one_le)
        _ ≤ Real.log Y := by
          rw [← Real.log_prod (fun a ha => by
            exact_mod_cast (Nat.prime_of_mem_primeFactors ha).ne_zero), ← Nat.cast_prod]
          apply Real.log_le_log
          · exact_mod_cast Finset.prod_pos (fun a ha => (Nat.prime_of_mem_primeFactors ha).pos)
          · exact_mod_cast (Nat.le_of_dvd hm0 (Nat.prod_primeFactors_dvd m)).trans hmY
    _ = _ := by simp

theorem hyper_bound : ∀ᶠ Y : ℕ in atTop,
    hyper Y ≤ (21/20 : ℝ) * Y * Real.log (Y : ℝ) := by
  have ht : ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ (21/20 : ℝ) * n := by
    have h := Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 21/20)),
      eventually_gt_atTop 0] with n hn hn0
    exact ((div_lt_iff₀ (by exact_mod_cast hn0 : (0 : ℝ) < n)).mp hn).le
  obtain ⟨K, hK⟩ := eventually_atTop.1 ht
  filter_upwards [eventually_ge_atTop (K*K)] with Y hY
  calc
    hyper Y ≤ (21/20 : ℝ) *
        ∑ a ∈ (Nat.sqrt Y).primesLE, ((Y/a : ℕ) : ℝ) * Real.log a := by
      unfold hyper
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨haY, hap⟩ := Nat.mem_primesLE.mp ha
      have hdiv : K ≤ Y/a := (Nat.le_div_iff_mul_le hap.pos).mpr
        ((Nat.mul_le_mul (Nat.le_sqrt.mpr hY) haY).trans (Nat.sqrt_le Y))
      rw [← mul_sum, ← Chebyshev.theta_eq_sum_primesLE_log]
      have hlog : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast hap.one_le)
      exact (mul_le_mul_of_nonneg_left (hK _ hdiv) hlog).trans_eq (by ring)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (log_multiples Y) (by norm_num)

end
end ZpMass
