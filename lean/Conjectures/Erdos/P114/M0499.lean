import Conjectures.Erdos.P114.M0481
noncomputable section
open scoped BigOperators
namespace EHP
theorem quartic_linear_kernel_bound (q : ℕ) :
    curvedRayKernelBound ((q:ℝ)+2-1/4) ((q:ℝ)+2) ≤ 8+2*(q:ℝ) := by
  by_cases hq : q = 0
  · subst q
    norm_num [curvedRayKernelBound]
    linarith [Real.pi_lt_d4]
  · have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hm : min ((q:ℝ)+2-1/4-1) 1 = 1 := min_eq_right (by linarith)
    have hv : 0 < (q:ℝ)+2-1/4 := by linarith
    have hi : 1/((q:ℝ)+2-1/4) ≤ 1 := (div_le_one hv).mpr (by linarith)
    have hp := mul_le_mul_of_nonneg_right (show Real.pi ≤ 4 by linarith [Real.pi_lt_d4])
      (show 0 ≤ (q:ℝ)+2 by positivity)
    unfold curvedRayKernelBound
    rw [hm, div_one]
    linarith
theorem quartic_linear_weight_bound (s : ℝ) (hs : (625/256:ℝ) ≤ s) (q : ℕ) :
    curvedLinearWeight (1/4) s q ≤ (8+2*(q:ℝ))*(256/625:ℝ)^(q+2) := by
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hinv : s⁻¹ ≤ (256/625:ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ hs0).mpr (by linarith)
  have hp : s^(-((q:ℝ)+2)) ≤ (256/625:ℝ)^(q+2) := by
    rw [show -((q:ℝ)+2) = -((q+2:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg hs0.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hs0.le) hinv _
  unfold curvedLinearWeight
  exact mul_le_mul (quartic_linear_kernel_bound q) hp
    (Real.rpow_nonneg hs0.le _) (by positivity)
theorem quartic_linear_square_majorant :
    Summable (fun q : ℕ => ((8+2*(q:ℝ))*(256/625:ℝ)^(q+2))^2) ∧
      (∑' q : ℕ, ((8+2*(q:ℝ))*(256/625:ℝ)^(q+2))^2) ≤ (8/5:ℝ)^2 := by
  let r : ℝ := 256/625
  have hr : ‖r^2‖ < 1 := by norm_num [r]
  have h0 := hasSum_geometric_of_lt_one (sq_nonneg r) (by norm_num [r] : r^2<1)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hh := (((h0.mul_left (64:ℝ)).add (h1.mul_left 32)).add (h2.mul_left 4)).mul_left (r^4)
  have he (q : ℕ) :
      ((8+2*(q:ℝ))*r^(q+2))^2 =
        r^4*(64*(r^2)^q+32*((q:ℝ)*(r^2)^q)+4*((q:ℝ)^2*(r^2)^q)) := by
    have hp : (r^2)^q = (r^q)^2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 q]
    rw [hp, mul_pow, pow_add]
    ring
  have hs : HasSum (fun q : ℕ => ((8+2*(q:ℝ))*r^(q+2))^2)
      (r^4*(64*(1-r^2)⁻¹+32*(r^2/(1-r^2)^2)+4*(r^2*(1+r^2)/(1-r^2)^3))) := by
    simpa only [he] using hh
  refine ⟨hs.summable, ?_⟩
  change (∑' q : ℕ, ((8+2*(q:ℝ))*r^(q+2))^2) ≤ _
  rw [hs.tsum_eq]
  norm_num [r]
theorem quartic_linear_square_bound (s : ℝ) (hs : (625/256:ℝ) ≤ s) :
    Summable (fun q => (curvedLinearWeight (1/4) s q)^2) ∧
      (∑' q, (curvedLinearWeight (1/4) s q)^2) ≤ (8/5:ℝ)^2 := by
  have hpoint (q : ℕ) : (curvedLinearWeight (1/4) s q)^2 ≤
      ((8+2*(q:ℝ))*(256/625:ℝ)^(q+2))^2 :=
    pow_le_pow_left₀
      (curvedLinearWeight_nonneg (1/4) s (by norm_num)
        (le_trans (by norm_num : (0:ℝ)≤625/256) hs) q)
      (quartic_linear_weight_bound s hs q) 2
  obtain ⟨hmajor, hbound⟩ := quartic_linear_square_majorant
  have hi := Summable.of_nonneg_of_le (fun q => sq_nonneg (curvedLinearWeight (1/4) s q))
    hpoint hmajor
  exact ⟨hi, (hi.tsum_le_tsum hpoint hmajor).trans hbound⟩
end EHP
