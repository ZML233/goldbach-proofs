import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.BBFinal

section
/- The endpoint normalization follows BBFinal.lean, CountVolume
   (Goldbach-Proofs contributors, Apache-2.0). The upper bound uses the
   disjoint union of the kept window and the small primes. -/
noncomputable section
namespace L2cAlt
open Finset Filter Real Chebyshev BB.Count
open scoped Topology

private theorem volume_ceiling (N : ℕ) :
    volume N + theta ((N:ℝ)/100000) ≤ theta ((999:ℝ)*N/1000) := by
  let low := Nat.primesLE ⌊(N:ℝ)/100000⌋₊
  let high := Nat.primesLE ⌊(999:ℝ)*N/1000⌋₊
  have hlo (p : ℕ) (h : p ∈ low) : (p:ℝ) ≤ (N:ℝ)/100000 :=
    (Nat.le_floor_iff (by positivity)).mp (Nat.mem_primesLE.mp h).1
  have hd : Disjoint (pool N) low := by
    rw [Finset.disjoint_left]
    intro p hp h
    have ht : (N:ℝ) < 100000*(p:ℝ) := by exact_mod_cast (mem_pool.mp hp).1.1
    linarith [hlo p h]
  have hs : pool N ∪ low ⊆ high := by
    intro p hp
    apply Nat.mem_primesLE.mpr
    rcases mem_union.mp hp with h|h
    · have ht : (1000:ℝ)*p ≤ 999*(N:ℝ) := by exact_mod_cast (mem_pool.mp h).1.2
      exact ⟨Nat.le_floor (by linarith),(mem_pool.mp h).2.1⟩
    have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
    exact ⟨Nat.le_floor (by linarith [hlo p h]),(Nat.mem_primesLE.mp h).2⟩
  rw [volume,theta_eq_sum_primesLE,theta_eq_sum_primesLE,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => Real.log_natCast_nonneg p)

theorem volume_tendsto :
    Tendsto (fun N : ℕ => BB.Count.volume N / (N:ℝ)) atTop (𝓝 (0.99899:ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro u hu
    let c := (u+0.99899)/2
    have hc : c < 999/1000 - 1/100000 := by dsimp [c];linarith
    filter_upwards [volume_lower hc,eventually_gt_atTop 0] with N h hN
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    exact lt_of_lt_of_le (by dsimp [c];linarith : u < c) ((le_div_iff₀ hn).mpr h)
  intro u hu
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hb := tendsto_theta_div_atTop.comp
    ((hn.const_mul_atTop (by norm_num : (0:ℝ) < 999)).atTop_div_const
      (by norm_num : (0:ℝ) < 1000))
  have hf := tendsto_theta_div_atTop.comp
    (hn.atTop_div_const (by norm_num : (0:ℝ) < 100000))
  have h := (hb.mul_const ((999:ℝ)/1000)).sub (hf.div_const (100000:ℝ))
  have hh : 1*((999:ℝ)/1000) - 1/100000 < u := by linarith
  filter_upwards [h.eventually (eventually_lt_nhds hh),eventually_gt_atTop (0:ℕ)] with N hN hpos
  have hpos' : 0 < (N:ℝ) := by exact_mod_cast hpos
  change theta ((999:ℝ)*N/1000) / ((999:ℝ)*N/1000) * (999/1000) -
    theta ((N:ℝ)/100000) / ((N:ℝ)/100000) / 100000 < u at hN
  have h₁ : theta ((999:ℝ)*N/1000) / ((999:ℝ)*N/1000) * (999/1000) =
      theta ((999:ℝ)*N/1000) / N := by field_simp
  have h₂ : theta ((N:ℝ)/100000) / ((N:ℝ)/100000) / 100000 =
      theta ((N:ℝ)/100000) / N := by field_simp
  rw [h₁,h₂,← sub_div,div_lt_iff₀ hpos'] at hN
  rw [div_lt_iff₀ hpos']
  linarith only [hN,volume_ceiling N]

end L2cAlt
end
end
