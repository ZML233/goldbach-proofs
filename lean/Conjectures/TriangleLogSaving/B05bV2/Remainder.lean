import Conjectures.TriangleLogSaving.B05bV2.Center

/-! Separating the principal grid in the density and controlling all transition waves. -/

noncomputable section
namespace TLSJoin
open Real Finset

def totalGrid (n : ℕ) (u : ℝ) := ∑ i ∈ range (n+1), ‖gridSum i u‖

theorem totalGrid_cont (n : ℕ) : Continuous (totalGrid n) :=
  continuous_finsetSum _ fun _ _ => (kernel_continuous _ _ _).norm

theorem totalGrid_nonneg (n : ℕ) (u : ℝ) : 0 ≤ totalGrid n u :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem L_budget (n : ℕ) : L n ≤ budget n :=
  (show L n ≤ L n^2 by nlinarith [L_ge n]).trans (budget_large n)

theorem budget_one (n : ℕ) : 1 ≤ budget n := by linarith [L_budget n,L_ge n]

theorem J_total (n : ℕ) : ∑ i ∈ range (n+1), (J i:ℝ) ≤ 2*budget n := by
  calc
    _ ≤ ∑ _i ∈ range (n+1), 2*L n^2*(n+1:ℝ)^2 := by
      refine sum_le_sum fun i hi => (J_hi i).trans ?_
      have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hl := L_pos i
      have hl' := L_pos n
      have := L_mono.monotone h
      gcongr
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,budget]; push_cast; ring

theorem W_tail {n : ℕ} (h : Active n) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ L n+1) :
    ‖W u - raw (n+1) u‖ ≤ 19*budget n := by
  refine (tail_local h.pick.1 h.tail hl (hu.trans (center_band n))).trans ?_
  have hp := L_pos (n+1)
  linarith [div_le_self (by positivity : 0 ≤ 6*L (n+1)) hl,
    (L_grow n).2,L_budget n,budget_one n]

theorem W_total {n : ℕ} (h : Active n) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ L n+1) :
    ‖W u‖ ≤ totalGrid n u + 21*budget n := by
  have hw (i : ℕ) : ‖waves i u‖ ≤ ‖gridSum i u‖ + J i := by
    rcases lt_or_ge i initial with hi|hi
    · rw [waves,positive_empty hi,sum_empty,norm_zero]
      positivity
    · rw [waves_eq hi]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (bend_wave i u))
  have hr : ‖raw (n+1) u‖ ≤ totalGrid n u + 2*budget n := by
    refine (norm_sum_le_of_le _ (fun i _ => hw i)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add le_rfl (J_total n)
  linarith [norm_le_norm_sub_add (W u) (raw (n+1) u),W_tail h hl hu]

theorem W_center {n : ℕ} (h : Active n) {u : ℝ} (hl : L n-1 ≤ u) (hu : u ≤ L n+1) :
    ‖W u - gridSum n u‖ ≤ 23*budget n := by
  have hw (i : ℕ) (hi : i ∈ range (n+1)) :
      ‖waves i u - (if i = n then gridSum n u else 0)‖ ≤ 2*L n + J i := by
    by_cases he : i = n
    · subst i
      rw [ite_eq_left rfl,waves_eq h.pick.1,gridSum,add_sub_cancel_left]
      linarith [bend_wave n u,L_pos n]
    rw [ite_eq_right he,sub_zero]
    rcases lt_or_ge i initial with hi'|hi'
    · rw [waves,positive_empty hi',sum_empty,norm_zero]
      have := L_pos n
      positivity
    rw [waves_eq hi']
    have he' := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) he
    have hg := kernel_bound (A i) (M i) (earlier_chord h.pick he' hl hu)
    exact (norm_add_le _ _).trans (add_le_add (hg.trans (by linarith [L_mono he'])) (bend_wave _ _))
  have hr := norm_sum_le_of_le _ hw
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_self n)),
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hr
  push_cast at hr
  have hx : (n+1:ℝ)*(2*L n) ≤ 2*budget n := by
    have hi := mul_le_mul_of_nonneg_right (L_ge_n n) (L_pos n).le
    nlinarith [budget_large n]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (raw (n+1) u) _).trans ?_
  refine (add_le_add (W_tail h (by linarith [L_ge n]) hu) hr).trans ?_
  linarith [J_total n]

theorem g_scaled {x : ℝ} (hx : x₀ ≤ x) : √x * g x = -2*(W (log x)).re := by
  have hp := sqrt_pos.mpr (x₀_pos.trans_le hx)
  rw [g_eq hx,osc,mul_neg,mul_div_cancel₀ _ hp.ne',neg_mul]

theorem g_center {n : ℕ} (h : Active n) {x w : ℝ} (hx : 0 < x)
    (he : log x = L n+w) (hl : -1 ≤ w) (hu : w ≤ 1) :
    |√x * g x - pulse n w| ≤ 46*budget n := by
  have hx₀ := h.center hx (by linarith)
  have hh := (Complex.abs_re_le_norm _).trans
    (W_center h (u := L n+w) (by linarith) (by linarith))
  rw [Complex.sub_re] at hh
  rw [g_scaled hx₀,he,pulse_eq,← mul_sub,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end TLSJoin
