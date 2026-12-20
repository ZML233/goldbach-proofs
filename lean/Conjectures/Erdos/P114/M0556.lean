import Conjectures.Erdos.P114.M0542
import Conjectures.Erdos.P114.M0127
noncomputable section
open Finset Complex Real MeasureTheory Set Metric
namespace EHP
theorem rootProduct_le_mean_square {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (t : ℂ) (B : ℝ) (hB : 0≤B)
    (hs : (∑ i, ‖ξ i*t‖^2) ≤ (m:ℝ)*(B^2-1)) :
    ‖rootProduct ξ t‖ ≤ B^m := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hcent : (∑ i, ξ i*t)=0 := by rw [←sum_mul,hc,zero_mul]
  have hsum := centered_sum_squared_distances (fun i => ξ i*t) hcent 1
  simp only [norm_one,one_pow,mul_one] at hsum
  have hmean : (∑ i, ‖1-ξ i*t‖^2)/(m:ℝ) ≤ B^2 := by
    apply (div_le_iff₀ hmR).mpr
    linarith only [hsum,hs]
  let a := fun i => ‖1-ξ i*t‖^2
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) a
    (fun _ _ => zero_le_one) (by simpa using hmR) (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hprod := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) _)
    (h.trans hmean) m
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) hm.ne'] at hprod
  apply (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hB m)).mp
  simpa only [rootProduct,norm_prod,Finset.prod_pow,a,←pow_mul,mul_comm m 2] using hprod
theorem centered_rootProduct_unit {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hξ : ∀ j, ‖ξ j‖≤1) (hc : ∑ i, ξ i=0) (t : ℂ) (ht : ‖t‖≤1) :
    ‖rootProduct ξ t‖ ≤ (17/12:ℝ)^m := by
  apply rootProduct_le_mean_square hm ξ hc t _ (by norm_num)
  have hh : (∑ i, ‖ξ i*t‖^2) ≤ ∑ _ : Fin m, (1:ℝ) := by
    apply sum_le_sum
    intro i _
    have h := mul_le_mul (hξ i) ht (norm_nonneg _) zero_le_one
    simpa only [norm_mul,one_mul,one_pow] using
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) m]
private theorem sqrt_resolvent_power (A X Y : ℝ) (hA : 1/2≤A)
    (hX : 0≤X) (hY : 0≤Y) (hx : X^2≤2) (hy : Y^2=A) (N : ℕ) (hN : 0<N) :
    X*Y*(A⁻¹)^N ≤ 2^N := by
  have hpos : 0<A := by linarith
  have hpair : X*Y≤2*A := by
    apply (sq_le_sq₀ (mul_nonneg hX hY) (by positivity)).mp
    rw [mul_pow,hy]
    nlinarith only [mul_le_mul_of_nonneg_right hx hpos.le,
      mul_le_mul_of_nonneg_right hA hpos.le]
  have hi : A⁻¹ ≤ 2 := by rw [inv_eq_one_div]; apply (div_le_iff₀ hpos).mpr; linarith
  have hxy : X*Y*A⁻¹≤2 := by simpa only [mul_assoc,mul_inv_cancel₀ hpos.ne',mul_one] using
    mul_le_mul_of_nonneg_right hpair (inv_nonneg.mpr hpos.le)
  cases N with
  | zero => omega
  | succ j =>
    rw [pow_succ',pow_succ',←mul_assoc]
    exact mul_le_mul hxy (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi j) (by positivity) (by norm_num)
theorem outer_mode_bound_of_resolvent {m : ℕ} (hm : 0<m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖≤1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0<k) (hq : 0<q) (t u : ℂ)
    (h₁ : ‖H t‖^2≤2) (hu : ‖u‖<1) (B : ℝ) (hB : ‖rootProduct ξ u‖≤B) :
    ‖H t‖*‖exteriorModeMinus ξ H k q u‖ ≤ ((2:ℝ)^k*B)^q := by
  have h₂ := (rootResolvent_norm_bounds hm ξ hξ u ‖u‖ (norm_nonneg _) hu le_rfl).1
  have ha : 1/2≤‖rootResolvent ξ u‖ := le_trans
    (one_div_le_one_div_of_le (by positivity) (by linarith : 1+‖u‖≤2)) h₂
  have hh := sqrt_resolvent_power _ _ _ ha (norm_nonneg _) (norm_nonneg _) h₁
    (hH u (mem_ball_zero_iff.mpr hu)) (k*q) (Nat.mul_pos hk hq)
  calc
    _ = (‖H t‖*‖H u‖*(‖rootResolvent ξ u‖⁻¹)^(k*q))*‖rootProduct ξ u‖^q := by
      simp only [exteriorModeMinus,norm_mul,norm_pow,norm_inv,div_eq_mul_inv,mul_pow,inv_pow,pow_mul]
      ring
    _ ≤ 2^(k*q)*B^q := mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) hB _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,pow_mul]
theorem centered_outer_mode_bound {m : ℕ} (hm : 0<m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖≤1) (H : ℂ → ℂ)
    (hH : ∀ t ∈ ball (0:ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (hk : 0<k) (hq : 0<q) (t u : ℂ)
    (ht : ‖t‖≤1/2) (hu : ‖u‖<1) (B : ℝ) (hB : ‖rootProduct ξ u‖≤B) :
    ‖H t‖*‖exteriorModeMinus ξ H k q u‖ ≤ ((2:ℝ)^k*B)^q := by
  have h₁ := (rootResolvent_norm_bounds hm ξ hξ t (1/2) (by norm_num) (by norm_num) ht).2
  rw [← hH t (mem_ball_zero_iff.mpr (by linarith))] at h₁
  exact outer_mode_bound_of_resolvent hm ξ hξ H hH k q hk hq t u (by norm_num at h₁; exact h₁) hu B hB
end EHP
