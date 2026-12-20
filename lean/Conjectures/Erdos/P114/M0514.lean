import Conjectures.Erdos.P114.M0498
noncomputable section
namespace EHP
private theorem finite_diagonal_kernel (v : ℝ) (hv : 9/8≤v) :
    curvedRayKernelBound v 0 ≤ 10 := by
  have hmin : (1/8:ℝ) ≤ min (v-1) 1 := le_min (by linarith) (by norm_num)
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1)
    (by norm_num : (0:ℝ)<1/8) hmin
  have hi : 1/v≤1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold curvedRayKernelBound
  simpa only [mul_zero,zero_div,add_zero] using (show 1+1/v+1/min (v-1) 1 ≤ 10 by
    linarith only [hdiv,hi])
private theorem finite_off_diagonal_kernel (v b : ℝ) (hv : 11/8≤v) (hb : 0≤b) :
    curvedRayKernelBound v b ≤ 5*(1+b) := by
  have hmin : (3/8:ℝ) ≤ min (v-1) 1 := le_min (by linarith) (by norm_num)
  have hdiv := div_le_div_of_nonneg_left (show 0≤1+Real.pi*b/2 by positivity)
    (by norm_num : (0:ℝ)<3/8) hmin
  have hi : 1/v≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hpi := mul_le_mul_of_nonneg_right (show Real.pi ≤ 15/4 by linarith only [Real.pi_lt_d4]) hb
  unfold curvedRayKernelBound
  linarith only [hi,hdiv,hpi]
private theorem finite_radius_powers (s : ℝ) (hs : 25/9≤s) :
    s^(-(5/4:ℝ)) ≤ 3/10 ∧ s^(-(1/2:ℝ)) ≤ 3/5 := by
  constructor
  · apply (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<25/9) hs
      (by norm_num : -(5/4:ℝ)≤0)).trans
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 4,←Real.rpow_mul (by norm_num : (0:ℝ)≤25/9)]
    norm_num [Real.rpow_neg,Real.rpow_natCast]
  · apply (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<25/9) hs
      (by norm_num : -(1/2:ℝ)≤0)).trans
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (by norm_num : (0:ℝ)≤25/9)]
    norm_num [Real.rpow_neg,Real.rpow_natCast]
theorem finite_highPairKernel_le_offset (n j k : ℕ) (hn : 2≤n) (hn8 : n≤8)
    (hj : 2≤j) (hk : 2≤k) (s : ℝ) (hs : 25/9≤s)
    (m : ℤ) (hm : (k:ℤ)-(j:ℤ)=m*(n:ℤ)) :
    highPairKernel n (n:ℝ)⁻¹ s j k ≤ 3*curvedRowWeight m := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h8 : (n:ℝ)≤8 := by exact_mod_cast hn8
  have hJ : (2:ℝ)≤j := by exact_mod_cast hj
  have hK : (2:ℝ)≤k := by exact_mod_cast hk
  have hs0 : 0<s := by linarith
  have hs1 : 1≤s := by linarith
  have hmr : (k:ℝ)-(j:ℝ)=(m:ℝ)*(n:ℝ) := by exact_mod_cast hm
  have hd : |(k:ℝ)-(j:ℝ)|=(m.natAbs:ℝ)*(n:ℝ) := by
    rw [hmr,abs_mul,abs_of_pos hN,Nat.cast_natAbs,Int.cast_abs]
  have hab : |((j:ℝ)-(k:ℝ))*(n:ℝ)⁻¹|=(m.natAbs:ℝ) := by
    rw [abs_mul,abs_sub_comm (j:ℝ) (k:ℝ),hd,abs_of_pos (inv_pos.mpr hN)]
    field_simp
  have hsum : (m.natAbs:ℝ)*(n:ℝ)+4 ≤ (j:ℝ)+k := by
    rw [← hd]
    have h : |(k:ℝ)-(j:ℝ)|≤(j:ℝ)+k-4 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [h]
  have hpow := finite_radius_powers s hs
  unfold highPairKernel
  split_ifs with h
  · have hh := (lt_div_iff₀ hN).mp (by simpa only [div_eq_mul_inv] using h.2)
    have hn2 : (n:ℝ)+2≤(j:ℝ)+k := by
      have hi : n+1 < j+k := by exact_mod_cast (show (n:ℝ)+1<(j:ℝ)+k by linarith only [hh])
      exact_mod_cast (show n+2≤j+k by omega)
    rw [hab]
    by_cases hm0 : m=0
    · subst m
      simp only [Int.natAbs_zero,Nat.cast_zero,curvedRowWeight,add_zero,pow_zero,mul_one]
      have hv : 9/8 ≤ ((j:ℝ)+k-1)*(n:ℝ)⁻¹ := by
        rw [←div_eq_mul_inv]; apply (le_div_iff₀ hN).mpr; linarith only [hn2,h8]
      have he : -((j:ℝ)+k)*(n:ℝ)⁻¹ ≤ -(5/4:ℝ) := by
        rw [←div_eq_mul_inv]; apply (div_le_iff₀ hN).mpr; linarith only [hn2,h8]
      have hdec := (Real.rpow_le_rpow_of_exponent_le hs1 he).trans hpow.1
      exact (mul_le_mul (finite_diagonal_kernel _ hv) hdec
        (Real.rpow_nonneg hs0.le _) (by norm_num)).trans (by norm_num)
    · have hm1 : (1:ℝ) ≤ (m.natAbs:ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm0))
      have hmN := mul_le_mul_of_nonneg_right hm1 hN.le
      have hv : 11/8 ≤ ((j:ℝ)+k-1)*(n:ℝ)⁻¹ := by
        rw [←div_eq_mul_inv]; apply (le_div_iff₀ hN).mpr; linarith only [hsum,h8,hmN]
      have he : -((j:ℝ)+k)*(n:ℝ)⁻¹ ≤ -(m.natAbs:ℝ) + -(1/2:ℝ) := by
        rw [←div_eq_mul_inv]; apply (div_le_iff₀ hN).mpr; linarith only [hsum,h8]
      have hb : s^(-(m.natAbs:ℝ)) ≤ (2/5:ℝ)^m.natAbs := by
        rw [Real.rpow_neg hs0.le,Real.rpow_natCast,←inv_pow]
        apply pow_le_pow_left₀ (inv_nonneg.mpr hs0.le)
        rw [←one_div]; exact (div_le_iff₀ hs0).mpr (by linarith)
      have hdec := Real.rpow_le_rpow_of_exponent_le hs1 he
      rw [Real.rpow_add hs0] at hdec
      have hdec' := hdec.trans (mul_le_mul hb hpow.2 (Real.rpow_nonneg hs0.le _) (by positivity))
      have hker := finite_off_diagonal_kernel _ _ hv (Nat.cast_nonneg m.natAbs)
      apply (mul_le_mul hker hdec' (Real.rpow_nonneg hs0.le _) (by positivity)).trans
      unfold curvedRowWeight
      linarith
  · unfold curvedRowWeight
    positivity
theorem finite_high_pair_rows (n : ℕ) (hn : 2≤n) (hn8 : n≤8) (s : ℝ) (hs : 25/9≤s) :
    (∀ j, Summable (fun k => highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2))) ∧
    (∀ j, (∑' k, highPairKernel n (n:ℝ)⁻¹ s (j+2) (k+2)) ≤ 41/3) := by
  obtain ⟨h₁,h₂⟩ := high_pair_rows_of_offset_bound n s 3 (by linarith) (by norm_num)
    (fun j k hj hk m hm => finite_highPairKernel_le_offset n j k hn hn8 hj hk s hs m hm)
  exact ⟨h₁,fun j => (h₂ j).trans (by norm_num)⟩
end EHP
