import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Tail

noncomputable section
open Finset Filter
open scoped Classical
namespace QRank

def largeN (N : ℕ) := 4 ≤ N ∧ 3 ≤ L N ∧ 1 ≤ Real.log (L N) ∧
  200 * Real.log (L N) ≤ L N

theorem eventually_large : ∀ᶠ N : ℕ in atTop, largeN N := by
  have t : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/200)
  filter_upwards [eventually_ge_atTop 4, t.eventually (eventually_ge_atTop 3),
    (Real.tendsto_log_atTop.comp t).eventually (eventually_ge_atTop 1), t.eventually h]
    with N hn hl hu hv
  change 1 ≤ Real.log (L N) at hu
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (by linarith : 0 ≤ L N),
    abs_of_nonneg (by linarith : 0 ≤ Real.log (L N))] at hv
  exact ⟨hn,hl,hu,by linarith⟩

theorem y_pos {N : ℕ} (h : largeN N) : 0 < Y N := by
  have hN : 0 < N := by have := h.1; omega
  have hl : 0 < L N := by linarith [h.2.1]
  have hf : 0 < fac N := lt_of_lt_of_le zero_lt_one (fac_one N)
  unfold Y
  positivity

theorem rate_ge {N : ℕ} {η : ℝ} (h : largeN N) (he : 0 ≤ η) :
    η ≤ rate N η ∧ 1 / L N ≤ rate N η ∧ 0 ≤ rate N η := by
  have hl : 0 < L N := by linarith [h.2.1]
  have hv := div_le_div_of_nonneg_right h.2.2.1 hl.le
  have hw : 0 ≤ 1 / L N := by positivity
  unfold rate
  exact ⟨by linarith,by linarith,by linarith⟩

theorem exc_w {N : ℕ} {η : ℝ} (h : largeN N) (he : 0 ≤ η) :
    2 * (exceptions N).card ≤ 10 * rate N η * Y N := by
  have hN : 0 < N := by have := h.1; omega
  have hl : 0 < L N := by linarith [h.2.1]
  have ha : (N:ℝ) / L N^2 ≤ Y N := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (fac_one _)
  calc
    _ ≤ 2 * (5 * ((N:ℝ) / L N^3)) := by gcongr; exact exc_card N hN h.2.1
    _ = 10 * (1 / L N) * ((N:ℝ)/L N^2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (rate_ge h he).2.1 (by norm_num))
      ha (by positivity) (mul_nonneg (by norm_num) (rate_ge h he).2.2)

end QRank
