import Conjectures.TriangleLogSaving.B05bV2.Shift
import Conjectures.TriangleLogSaving.B05bV2.Selected
import Conjectures.TriangleLogSaving.B05bV2.Explicit

/-! Approximate the primitive throughout the reflected half of the triangle. -/

noncomputable section
namespace TLSJoin
open Real Finset Filter Topology

structure Active (n : ℕ) : Prop where
  pick : chosen n
  small : narrow n
  past : cutoff ≤ L n - 1
  tail : remCost (n+1) ≤ 1
  start : x₀ ≤ T n

theorem active_event : ∀ᶠ n in atTop, chosen n → Active n := by
  filter_upwards [narrow_event,L_top.eventually (eventually_ge_atTop (cutoff+1)),
    (remCost_zero.comp (tendsto_add_atTop_nat 1)).eventually_le_const zero_lt_one,
    T_top.eventually (eventually_ge_atTop x₀)] with n h hl ht hx hp
  exact ⟨hp,h,by linarith,ht,hx⟩

theorem center_band (n : ℕ) : L n+1 ≤ band (n+1) := by
  unfold band
  linarith [(L_grow n).1,L_ge n]

theorem center_others {n i : ℕ} (hn : chosen n) {u : ℝ} (hl : L n-1 ≤ u)
    (hu : u ≤ L n+1) (hi : i ≠ n) : ‖piece 0 u i‖ ≤ major i := by
  rcases lt_or_ge i initial with h|h
  · rw [piece,block_empty h,sum_empty,norm_zero]
    exact (major_pos _).le
  refine piece_major h (by simpa using (A_pos i).le) ?_
  rcases hi.lt_or_gt with h'|h'
  · exact (earlier_chord hn h' hl hu).trans
      (mul_le_mul_of_nonneg_right (by linarith [L_pos i]) (norm_nonneg _))
  · exact major_chord (by linarith [L_ge n])
      (hu.trans ((center_band n).trans (band_mono.monotone h')))

theorem series_center {n : ℕ} (hn : chosen n) {u : ℝ} (hl : L n-1 ≤ u)
    (hu : u ≤ L n+1) :
    ‖series 0 u - piece 0 u n‖ ≤ ∑' i, major i := by
  let F (i : ℕ) := if i = n then (0:ℂ) else piece 0 u i
  have hb (i : ℕ) : ‖F i‖ ≤ major i := by
    by_cases h : i = n
    · unfold F
      rw [ite_eq_left h,norm_zero]
      exact (major_pos i).le
    · unfold F
      rw [ite_eq_right h]
      exact center_others hn hl hu h
  have hs := (major_sum.of_norm_bounded hb).norm
  rw [series,(piece_summable 0 (by linarith [L_ge n] : 1 ≤ u)).tsum_eq_add_tsum_ite n,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb major_sum)

def allowance := (∑' i, major i) + 1 + |(1 + boundaryValue x₀).re|

theorem allowance_ge : 1 ≤ allowance := by
  have hs : 0 ≤ ∑' i, major i := tsum_nonneg (fun i => (major_pos i).le)
  unfold allowance
  linarith [abs_nonneg (1 + boundaryValue x₀).re]

theorem allowance_pos : 0 < allowance := zero_lt_one.trans_le allowance_ge

theorem Active.center {n : ℕ} (h : Active n) {x : ℝ} (hx : 0 < x)
    (hl : L n-1 ≤ log x) : x₀ ≤ x := by
  rw [x₀,← Real.le_log_iff_exp_le hx]
  exact h.past.trans hl

theorem prim_center {n : ℕ} (h : Active n) {x w : ℝ} (hx : 0 < x)
    (he : log x = L n+w) (hl : -1 ≤ w) (hu : w ≤ 1) :
    |prim x - √x * shape n w| ≤ √x * allowance := by
  have hx₀ := h.center hx (by linarith)
  have hs := series_center h.pick (u := L n+w) (by linarith) (by linarith)
  have hr := (Complex.abs_re_le_norm _).trans hs
  rw [Complex.sub_re] at hr
  have hp := (abs_sub_le _ (piece 0 (L n+w) n).re _).trans
    (add_le_add hr (piece_shape h.pick.1 h.small w))
  have hi := congrArg Complex.re (prim_as_series hx₀)
  rw [Complex.ofReal_re,Complex.sub_re,boundaryValue,Complex.re_ofReal_mul,he] at hi
  have hx' : 1 ≤ √x := one_le_sqrt.mpr (by linarith [x₀_ge])
  rw [hi,sub_right_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),allowance,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hp (sqrt_nonneg _))
    (le_mul_of_one_le_left (abs_nonneg _) hx')

end TLSJoin
