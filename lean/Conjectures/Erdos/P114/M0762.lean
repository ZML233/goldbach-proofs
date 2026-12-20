import Conjectures.Erdos.P114.M0077
noncomputable section
namespace EHP
theorem quartic_curved_start_bounds (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72) :
    (625/256:ℝ) ≤ curvedRayStart τ (5/2) ∧ curvedRayStart τ (5/2) ≤ 5/2 := by
  have ht : τ*(5/2) ≤ 1/2 := by linarith
  have hgpos : 0 < Real.sqrt (1+(τ*(5/2))^2) := Real.sqrt_pos.mpr (by positivity)
  have hgsq := Real.sq_sqrt (show 0 ≤ 1+(τ*(5/2))^2 by positivity)
  have hgupper : Real.sqrt (1+(τ*(5/2))^2) ≤ 128/125 := by
    nlinarith [Real.sqrt_nonneg (1+(τ*(5/2))^2),
      mul_nonneg hτ.le (sub_nonneg.mpr hsmall)]
  refine ⟨?_, (curvedRayStart_bounds τ (5/2) hτ (by norm_num) ht).2.1⟩
  unfold curvedRayStart
  exact (le_div_iff₀ hgpos).mpr (by linarith)
theorem quartic_cutoff_rpow_bound : (5/2:ℝ)^(5/4:ℝ) ≤ 16/5 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast ((5/2:ℝ)^(5/4:ℝ)) 4,
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤5/2)]
  norm_num
theorem quartic_tau_rpow_bound (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ ≤ 1/72) :
    τ^(3/4:ℝ) ≤ 1/24 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
  rw [← Real.rpow_natCast (τ^(3/4:ℝ)) 4, ← Real.rpow_mul hτ]
  norm_num only [show (3/4:ℝ)*(4:ℝ) = 3 by norm_num, Real.rpow_natCast]
  have ht := pow_le_pow_left₀ hτ hsmall 3
  norm_num at ht ⊢
  linarith
theorem quartic_sqrt_energy_bound : Real.sqrt (7/8:ℝ) ≤ 15/16 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤7/8), Real.sqrt_nonneg (7/8:ℝ)]
theorem quartic_curved_error_endpoint (τ h B s : ℝ)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (_hh0 : 0 ≤ h) (hh : h ≤ 3/32+3*τ/8)
    (hB0 : 0 ≤ B) (hB : B ≤ 19/2)
    (hs0 : 0 ≤ s) (hs : s ≤ 5/2) :
    2*h*B*τ^(3/4:ℝ) +
      2*τ*s^(5/4:ℝ)*(3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5)) ≤ 29/50 := by
  have hh' : h ≤ 19/192 := by linarith
  have hfirst : 2*h*B*τ^(3/4:ℝ) ≤ 2/25 := by
    have ht := quartic_tau_rpow_bound τ hτ.le hsmall
    have hm := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ)≤2))
        hB hB0 (by norm_num : (0:ℝ)≤2*(19/192)))
      ht (Real.rpow_nonneg hτ.le _) (by norm_num : (0:ℝ)≤2*(19/192)*(19/2))
    norm_num at hm
    linarith
  have hp : s^(5/4:ℝ) ≤ 16/5 :=
    (Real.rpow_le_rpow hs0 hs (by norm_num)).trans quartic_cutoff_rpow_bound
  have he : 3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5) ≤ 45/8 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤7/8)]
    linarith [quartic_sqrt_energy_bound]
  have he0 : 0 ≤ 3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5) := by positivity
  have hlast : 2*τ*s^(5/4:ℝ)*(3*(Real.sqrt (7/8:ℝ))^2+2*Real.sqrt (7/8:ℝ)*(8/5)) ≤ 1/2 := by
    have hm := mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤2))
        hp (Real.rpow_nonneg hs0 _) (by norm_num : (0:ℝ)≤2*(1/72)))
      he he0 (by norm_num : (0:ℝ)≤2*(1/72)*(16/5))
    norm_num at hm ⊢
    exact hm
  linarith
end EHP
