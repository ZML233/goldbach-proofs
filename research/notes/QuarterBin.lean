import QuarterWide
namespace QuarterFifth.Recovery
open Filter Finset RoughRefuteSemiprimes
open scoped Topology

/-- Fixed positive logarithmic interval, before removing divisors of N. -/
theorem bin_limit (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ => primeRecPrefix ((N:ℝ)^b) -
      primeRecPrefix ((N:ℝ)^a)) atTop (𝓝 (Real.log (b/a))) := by
  have hu : Tendsto (fun N : ℕ => (N:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun N : ℕ => (N:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr : Tendsto Mertens.E₂p atTop (𝓝 (0 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have h := ((herr.comp hu).sub (herr.comp hl)).const_add (Real.log (b/a))
  rw [sub_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hn
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hpos : (0:ℝ) < N := by linarith
  have hL := Real.log_pos hn'
  have hd : Real.log (Real.log ((N:ℝ)^b)) -
      Real.log (Real.log ((N:ℝ)^a)) = Real.log (b/a) := by
    rw [Real.log_rpow hpos, Real.log_rpow hpos, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  simp only [Function.comp_apply]
  unfold primeRecPrefix
  rw [Mertens.sum_prime_div_eq, Mertens.sum_prime_div_eq]
  linarith only [hd]

theorem bin_weight (j : ℝ) (hj : 1 < j) :
    1/j ≤ Real.log (j/(j-1)) := by
  have hp : 0 < j := by linarith
  have ht : 0 < j-1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ht hp)
  rw [Real.log_div ht.ne' hp.ne'] at h
  rw [Real.log_div hp.ne' ht.ne']
  have he : (j-1)/j = 1-1/j := by field_simp
  linarith
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.bin_limit
#print axioms QuarterFifth.Recovery.bin_weight
