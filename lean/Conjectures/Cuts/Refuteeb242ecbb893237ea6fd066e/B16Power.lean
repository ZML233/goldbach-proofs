import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Base

namespace V16
open V17 Finset MeasureTheory Filter
noncomputable section

def cap (K : ℕ) : ℕ := ⌊h K ^ (1/8 : ℝ)⌋₊

lemma cap_sq_le_Q {K : ℕ} (hh : 1 ≤ h K) : cap K ^ 2 ≤ Q K := by
  have h0 : 0 ≤ h K := le_trans zero_le_one hh
  have hc : (cap K : ℝ) ≤ h K ^ (1/8 : ℝ) := Nat.floor_le (by positivity)
  unfold Q
  apply Nat.le_floor
  rw [Nat.cast_pow]
  calc
    (cap K : ℝ) ^ 2 ≤ (h K ^ (1/8 : ℝ)) ^ 2 := by gcongr
    _ = h K ^ (1/4 : ℝ) := by
      rw [← Real.rpow_mul_natCast h0]
      norm_num

lemma eventually_cap_Q :
    ∀ᶠ K : ℕ in atTop, 0 < cap K ∧ 9 * cap K < Q K ∧
      cap K ^ 3 ≤ Q K ^ 2 ∧ (Q K : ℝ) ≤ h K ∧ 2000 ≤ Q K := by
  have ht : Tendsto (fun K => h K ^ (1/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/8 by norm_num)).comp h_tendsto
  filter_upwards [h_tendsto.eventually_ge_atTop 1, ht.eventually_ge_atTop 50] with K hh hx
  have hc : 50 ≤ cap K := Nat.le_floor (by simpa using hx)
  have hsq := cap_sq_le_Q hh
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) hsq
  · calc
      cap K ^ 3 ≤ cap K ^ (2 * 2) := pow_le_pow_right₀ (by omega) (by decide)
      _ = (cap K ^ 2) ^ 2 := pow_mul _ _ _
      _ ≤ Q K ^ 2 := by gcongr
  · have h0 : 0 ≤ h K := le_trans zero_le_one hh
    unfold Q
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hh (by norm_num))
  · calc
      2000 ≤ 50 ^ 2 := by decide
      _ ≤ cap K ^ 2 := by gcongr
      _ ≤ Q K := hsq

private lemma M_eq_floor_rpow {K : ℕ} (hh : 1 ≤ h K) (ε : ℝ) :
    M K ε = ⌊h K ^ (ε/5)⌋₊ := by
  unfold M
  rw [params_R_pow hh, show ε / 100 * ((20 : ℕ) : ℝ) = ε / 5 by push_cast; ring]

lemma eventually_mul_M_lt_rpow {C ε a : ℝ} (hC : 0 < C) (ha : ε/5 < a) :
    ∀ᶠ K : ℕ in atTop, C * (M K ε : ℝ) < h K ^ a := by
  have ht : Tendsto (fun K => h K ^ (a - ε/5)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp h_tendsto
  filter_upwards [h_tendsto.eventually_ge_atTop 1, ht.eventually_gt_atTop C] with K hh hx
  have h0 : 0 < h K := lt_of_lt_of_le zero_lt_one hh
  have hm : (M K ε : ℝ) ≤ h K ^ (ε/5) := by
    rw [M_eq_floor_rpow hh]
    exact Nat.floor_le (by positivity)
  calc
    C * (M K ε : ℝ) ≤ C * h K ^ (ε/5) := mul_le_mul_of_nonneg_left hm hC.le
    _ < h K ^ (a - ε/5) * h K ^ (ε/5) := mul_lt_mul_of_pos_right hx (by positivity)
    _ = h K ^ a := by rw [← Real.rpow_add h0, sub_add_cancel]

private lemma eventually_M_lt_floor {ε a : ℝ} (he : 0 < ε) (ha : ε/5 < a) :
    ∀ᶠ K : ℕ in atTop, 5 * M K ε < ⌊h K ^ a⌋₊ := by
  filter_upwards [eventually_mul_M_lt_rpow (C := 6) (by norm_num) ha,
    (R_tendsto he).eventually_ge_atTop 2] with K hx hr
  have hm := (params_M_floor hr).1
  apply Nat.le_floor
  push_cast
  linarith

lemma eventually_M_lt_cap {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, 5 * M K ε < cap K := by
  exact eventually_M_lt_floor he (by norm_num; linarith)

lemma eventually_M_sep {ε η : ℝ} (he : 0 < ε) (heη : ε < η) (_hη : η < 1/2) :
    ∀ᶠ K : ℕ in atTop, 5 * M K ε < 3 * M K η := by
  filter_upwards [h_tendsto.eventually_ge_atTop 1,
    eventually_M_lt_floor (a := η/5) he (by linarith)] with K hh hm
  rw [← M_eq_floor_rpow hh η] at hm
  omega

lemma eventually_mul_M_le_h {C ε : ℝ} (hC : 0 < C) (_he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, C * (M K ε : ℝ) ≤ h K := by
  filter_upwards [eventually_mul_M_lt_rpow (ε := ε) (a := 1) hC (by linarith)] with K hx
  rw [Real.rpow_one] at hx
  exact hx.le

end
end V16
