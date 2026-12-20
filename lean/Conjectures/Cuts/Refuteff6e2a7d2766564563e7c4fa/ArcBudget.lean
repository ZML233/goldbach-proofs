import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcScale

/-! Pay for the prime term, the omitted large prime divisors of the
denominator, and the truncated inclusion-exclusion sum at the same time. -/

namespace GN06.Arc
open GN06.Segments GN06.ColumnGraph
noncomputable section

variable {k N J B C D R : ℝ}

set_option maxRecDepth 8192 in
private theorem bulk (hk : 1 ≤ k) (hb : 0 ≤ B) (h : k^200 * B ≤ N)
    {E : ℝ} (he : E ≤ k^6*B) : E*k^140 ≤ N := by
  calc
    _ ≤ k^6*B*k^140 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = k^146*B := by ring
    _ ≤ k^200*B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by decide)) hb
    _ ≤ N := h

set_option maxRecDepth 8192 in
private theorem fine (hk : 1 ≤ k) (hn : 0 ≤ N) (hu : J ≤ 40001*N)
    (hc : 0 ≤ C) (hC : C ≤ k) (hd : k^250 ≤ D)
    {A : ℝ} (ha : 0 ≤ A) (hA : A*40001 ≤ k) :
    A * (J * (C/D)) * k^140 ≤ N := by
  have hd' : 0 < D := lt_of_lt_of_le (by positivity) hd
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd']
  calc
    _ = A*J*C*k^140 := by ring
    _ ≤ A*(40001*N)*k*k^140 :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hu ha) hC hc (by positivity)) (by positivity)
    _ = N * ((A*40001)*k^141) := by ring
    _ ≤ N * (k*k^141) := by gcongr
    _ = N * k^142 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hk (by decide : 142 ≤ 250)).trans hd) hn

set_option maxRecDepth 8192 in
theorem aggregate (hk : 2^400 ≤ k) (hb : 1 ≤ B) (h : k^200*B ≤ N)
    (hu : J ≤ 40001*N) (hc : 0 ≤ C) (hC : C ≤ k)
    (hd : k^250 ≤ D) (hr : R ≤ 4*B) :
    k^6*B + 2^170*(J/k^499+k) + 2^160*(2^160*(J*(C/D)+R)) ≤ N / k^132 := by
  have split400 : (2:ℝ)^400 = 2^200 * 2^200 := pow_add _ 200 200
  have hk₁ : 1 ≤ k := (by rw [split400]; norm_num : (1:ℝ) ≤ 2^400).trans hk
  have h₀ := zero_le_one.trans hb
  have hn : 0 ≤ N := le_trans (by positivity) h
  have h₁ := bulk hk₁ h₀ h (le_refl _)
  have h₂ : 2^170*(J/k^499)*k^140 ≤ N := by
    rw [← mul_one J, mul_div_assoc]
    exact fine hk₁ hn hu zero_le_one hk₁ (pow_le_pow_right₀ hk₁ (by decide : 250 ≤ 499))
      (by positivity) ((by rw [split400]; norm_num : (2:ℝ)^170*40001 ≤ 2^400).trans hk)
  have h₃ : 2^170*k*k^140 ≤ N := by
    apply bulk hk₁ h₀ h
    have hle : 2^170 ≤ k := (by rw [split400]; norm_num : (2:ℝ)^170 ≤ 2^400).trans hk
    exact le_trans (mul_le_mul_of_nonneg_right hle (by positivity))
      (le_trans (by rw [← sq]; exact pow_le_pow_right₀ hk₁ (by decide))
        (le_mul_of_one_le_right (by positivity) hb))
  have h₄ : 2^160*(2^160*(J*(C/D)))*k^140 ≤ N := by
    rw [← mul_assoc (2^160:ℝ) (2^160:ℝ)]
    exact fine hk₁ hn hu hc hC hd (by positivity)
      ((by rw [split400]; norm_num : (2:ℝ)^160*2^160*40001 ≤ 2^400).trans hk)
  have h₅ : 2^160*(2^160*R)*k^140 ≤ N := by
    apply bulk hk₁ h₀ h
    calc
      _ ≤ 2^160*(2^160*(4*B)) := by gcongr
      _ = (2^160*2^160*4)*B := by ring
      _ ≤ k^6*B := mul_le_mul_of_nonneg_right
        (((by rw [split400]; norm_num : (2:ℝ)^160*2^160*4 ≤ 2^400).trans hk).trans
          (le_self_pow₀ hk₁ (by decide))) h₀
  have hk₈ : 5 ≤ k^8 := ((by rw [split400]; norm_num : (5:ℝ) ≤ 2^400).trans hk).trans
    (le_self_pow₀ hk₁ (by decide))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < k^8)
  rw [mul_assoc,← pow_add]
  change _ * k^140 ≤ _
  have hh := add_le_add (add_le_add h₁ (add_le_add h₂ h₃)) (add_le_add h₄ h₅)
  rw [mul_add (2^170:ℝ),mul_add (2^160:ℝ),mul_add (2^160:ℝ),add_mul,add_mul,add_mul,add_mul]
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hk₈ hn])

end
end GN06.Arc
