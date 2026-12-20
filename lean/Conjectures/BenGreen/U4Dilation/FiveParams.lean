import Conjectures.BenGreen.U4Dilation.Parameters

namespace GreenDilation
noncomputable section

variable {N K P s b u m e : ℝ} {r : ℕ}

lemma delete_size (hk : 2 ≤ K) (hs : N ≤ K*s)
    (hb : K^40*b ≤ N) (hb0 : 0 ≤ b) {a : ℝ} (ha : s ≤ a+b) (ha0 : 0 ≤ a) :
    N ≤ K^2*a := by
  have h0 : 0 < K := by linarith
  have h1 : 2*K*b ≤ N := by
    have h2 : 2*K ≤ K^40 := (mul_le_mul_of_nonneg_right hk h0.le).trans
      ((sq K).symm.le.trans (base_pow hk (by decide)))
    exact (mul_le_mul_of_nonneg_right h2 hb0).trans hb
  have h2 : N ≤ 2*K*a := by
    linarith only [h1,hs,mul_le_mul_of_nonneg_left ha h0.le]
  rw [sq]
  exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk h0.le) ha0)

lemma five_density (hk : 2 ≤ K) (hn : 0 < N) (hs : N ≤ K^2*s) :
    (K^3)⁻¹ ≤ K⁻¹ * s / N := by
  have h0 : 0 < K := by linarith
  rw [le_div_iff₀ hn,inv_mul_le_iff₀ (by positivity)]
  exact hs.trans_eq (by field_simp)

lemma five_bad (hk : 2 ≤ K) (hn : 0 < N) (hu : (K^3)⁻¹ ≤ u)
    (hb : K^40*b ≤ N) (hb0 : 0 ≤ b) : b ≤ u^8 * N / 256 := by
  have h0 : 0 < K := by linarith
  have hc : 256 ≤ K^8 := by convert two_pow_le hk 8 using 1; norm_num
  have ht : 256 * K^24 ≤ K^40 := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K^24)).trans ?_
    rw [← pow_add]
    exact base_pow hk (by decide)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 8) hn.le) (by norm_num))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 256), inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc
    _ = 256 * K^24 * b := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ht hb0).trans hb

lemma five_epsilon (hk : 2 ≤ K) (hu : (K^3)⁻¹ ≤ u) :
    (K^20)⁻¹ ≤ u^4 / (16 * Real.sqrt (K^2)) := by
  have h0 : 0 < K := by linarith
  have hc : 16 ≤ K^4 := by convert two_pow_le hk 4 using 1; norm_num
  rw [Real.sqrt_sq h0.le]
  calc
    _ ≤ (K^17)⁻¹ := inv_anti₀ (by positivity) (base_pow hk (by decide))
    _ = ((K^3)⁻¹)^4 / (K^4*K) := by field_simp
    _ ≤ _ := div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hu 4) (by positivity)
      (mul_le_mul_of_nonneg_right hc h0.le)

lemma five_number (hk : 2 ≤ K) (hn : 0 < N) (hu : (K^3)⁻¹ ≤ u) (he : (K^20)⁻¹ ≤ e) :
    (K^215)⁻¹ * N^5 ≤ u^4 * e^10 * N^5 / 8 := by
  have h0 : 0 < K := by linarith
  have hc : 8 ≤ K^3 := by convert two_pow_le hk 3 using 1; norm_num
  calc
    _ = ((K^3)⁻¹)^4 * ((K^20)⁻¹)^10 * N^5 / K^3 := by field_simp
    _ ≤ _ := by
      refine div_le_div₀ (by positivity) ?_ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hu 4)
          (pow_le_pow_left₀ (by positivity) he 10) (by positivity) (by positivity)) (by positivity)

lemma five_amplitude (hk : 2 ≤ K) (hkp : K ≤ P) (hu : (K^3)⁻¹ ≤ u)
    (hm : m ≤ P^r) (hm0 : 0 < m) : (P^(r+7))⁻¹ ≤ u^2 / (2*Real.sqrt m) := by
  have h0 : 0 < K := by linarith
  have hp := h0.trans_le hkp
  have hP := hk.trans hkp
  have h1 : (P^3)⁻¹ ≤ u := (inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le hkp 3)).trans hu
  have h2 : Real.sqrt m ≤ P^r :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hm.trans (le_self_pow₀
      (one_le_pow₀ (by linarith : 1 ≤ P)) (by decide))⟩
  rw [pow_add]
  calc
    _ = ((P^3)⁻¹)^2 / (P * P^r) := by field_simp
    _ ≤ _ := div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
      (mul_le_mul hP h2 (by positivity) hp.le)

end
end GreenDilation
