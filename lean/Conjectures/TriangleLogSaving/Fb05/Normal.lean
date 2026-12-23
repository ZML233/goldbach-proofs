import Conjectures.TriangleLogSaving.Fb05.Model

namespace Band
open Finset Filter
open Real (log)

private theorem normal_product {n : ℕ} (hn : 2 ≤ n) :
    (∏ p ∈ Icc 3 n, (1+1/((p:ℝ)*((p:ℝ)-2)))) = 2*((n:ℝ)-1)/n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Icc_eq_empty_of_lt (show (2:ℕ) < 3 by decide)]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega : 3 ≤ n+1), ih, Nat.cast_add, Nat.cast_one]
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hpos : 0 < (n:ℝ)+1-2 := by linarith
    field_simp
    ring

private theorem normal_euler {n : ℕ} (hn : 2 ≤ n) : 1 ≤ euler n ∧ euler n ≤ 2 := by
  have hf (p : ℕ) (hp : p ∈ Icc 3 n) : 1 ≤ 1 + 1/((p:ℝ)*((p:ℝ)-2)) := by
    have h3 : 3 ≤ (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
    have h2 : 0 < (p:ℝ)-2 := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have hs : primes n ⊆ Icc 3 n := filter_subset _ _
  constructor
  · exact one_le_prod₀ fun p hp => hf p (hs hp)
  · unfold euler
    refine (prod_le_prod_of_subset_of_one_le₀ hs
      (fun p hp => zero_le_one.trans (hf p (hs hp))) (fun p hp _ => hf p hp)).trans ?_
    rw [normal_product hn]
    have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ h]
    linarith

private theorem normal_li {n : ℕ} (hn : 4 ≤ (n:ℝ)) :
    n/(4*log n) ≤ li n ∧ li n ≤ n/(2*log n) := by
  have ha : (n:ℝ)/2 ≤ 3*n/4 := by linarith
  have hl : 0 < log n := Real.log_pos (by linarith)
  have hu (u : ℝ) (h : u ∈ Set.Icc ((n:ℝ)/2) (3*n/4)) : 1 < u := by
    linarith [h.1]
  have hc : ContinuousOn (fun u : ℝ => 1/log u) (Set.Icc ((n:ℝ)/2) (3*n/4)) :=
    continuousOn_const.div
      (continuousOn_id.log fun u h => (zero_lt_one.trans (hu u h)).ne')
      (fun u h => (Real.log_pos (hu u h)).ne')
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ha hc
  unfold li
  constructor
  · calc
      _ = ∫ _u in ((n:ℝ)/2)..(3*n/4), 1/log n := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on ha intervalIntegrable_const hi fun u h =>
        one_div_le_one_div_of_le (Real.log_pos (hu u h))
          (Real.log_le_log (zero_lt_one.trans (hu u h)) (by linarith [h.2]))
  · calc
      _ ≤ ∫ _u in ((n:ℝ)/2)..(3*n/4), 1/(log n/2) := by
        refine intervalIntegral.integral_mono_on ha hi intervalIntegrable_const fun u h => ?_
        have hsq : (n:ℝ) ≤ u^2 := by linarith [h.1, sq_nonneg (u-2)]
        have hp := Real.log_le_log (by linarith : 0 < (n:ℝ)) hsq
        rw [Real.log_pow, Nat.cast_ofNat] at hp
        exact one_div_le_one_div_of_le (half_pos hl) (by linarith)
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

theorem normal : Normal := by
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨he,he'⟩ := normal_euler (show 2 ≤ n by omega)
  obtain ⟨hi,hi'⟩ := normal_li hn'
  have hl : 0 < log n := Real.log_pos (by linarith)
  have hne : 0 < (n:ℝ)*euler n := by positivity
  rw [le_div_iff₀ (by positivity : 0 < 2*log n)] at hi'
  rw [div_le_iff₀ (by positivity : 0 < 4*log n)] at hi
  refine ⟨?_,?_,he,he'⟩
  · unfold scal
    rw [div_le_div_iff₀ (by positivity) hne]
    linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n)]
  · unfold scal
    rw [div_le_div_iff₀ hne hl]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]

end Band
