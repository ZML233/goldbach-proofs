import Conjectures.TriangleLogSaving.B05bV2.WaveLimit

/-! Uniform bounds on the wave sum and all its finite averages, including at resonance. -/

noncomputable section
namespace TLSJoin
open Real Finset Filter Topology

theorem bend_wave (n : ℕ) (u : ℝ) : ‖∑ k ∈ range (J n), wave (yb n k*u)‖ ≤ J n :=
  (norm_sum_le _ _).trans (by simp)

theorem waves_abs {n : ℕ} (hn : initial ≤ n) (u : ℝ) :
    ‖waves n u‖ ≤ (M n:ℝ)+J n := by
  rw [waves_eq hn]
  exact (norm_add_le _ _).trans (add_le_add (kernel_abs _ _ _ _) (bend_wave _ _))

theorem waves_small (n : ℕ) (u : ℝ) :
    ‖waves n u‖ ≤ T n + 2*L n^4 := by
  rcases lt_or_ge n initial with h|h
  · rw [waves,positive_empty h,sum_empty,norm_zero]
    exact add_nonneg (T_pos _).le (by positivity)
  · exact (waves_abs h _).trans
      (add_le_add (by linarith [(good h).M_hi,T_pos n]) (J_poly n))

theorem raw_le {m n : ℕ} (hm : m ≤ n) (u : ℝ) :
    ‖raw m u‖ ≤ 3*(L n^5 * R n) := by
  have hl : 1 ≤ L n := by linarith [L_ge n]
  have hr : 1 ≤ R n := Real.one_le_exp_iff.mpr (by linarith)
  have hg : 1 ≤ L n^4 := one_le_pow₀ hl
  have hterm (i : ℕ) (hi : i ∈ range m) : ‖waves i u‖ ≤ 3*(L n^4 * R n) := by
    have hi' : i < n := (mem_range.mp hi).trans_le hm
    have ht : T i ≤ R n := by
      rw [T,R,Real.exp_le_exp]
      linarith [(L_grow i).1,L_mono.monotone hi']
    have hp : L i^4 ≤ L n^4 := pow_le_pow_left₀ (L_pos i).le (L_mono hi').le _
    exact (waves_small i u).trans (by
      linarith [le_mul_of_one_le_left (by linarith : 0 ≤ R n) hg,
        le_mul_of_one_le_right (by positivity : 0 ≤ L n^4) hr])
  have hs : (m:ℝ) ≤ L n := by linarith [L_ge_n n,Nat.cast_le (α := ℝ) |>.mpr hm]
  refine ((norm_sum_le _ _).trans (sum_le_sum hterm)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  calc
    _ ≤ L n * (3*(L n^4*R n)) :=
      mul_le_mul_of_nonneg_right hs (by have := R_pos n; positivity)
    _ = _ := by ring

theorem tail_local {n : ℕ} (hn : initial ≤ n) (hc : remCost (n+1) ≤ 1)
    {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ band (n+1)) :
    ‖W u - raw (n+1) u‖ ≤ 1 + 6*L (n+1)/u := by
  have hi := hn.trans (Nat.le_succ _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (raw (n+1) u+boundary (n+1) u) _).trans ?_
  rw [add_sub_cancel_left]
  exact add_le_add ((W_error hi hu hu').trans hc) (boundary_norm hu hu')

theorem main_wave_bound {n : ℕ} (hn : initial ≤ n) {u : ℝ} (hlo : band n ≤ u) :
    ‖kernel (A n) (mesh (L n)) (M n) u‖ ≤ 8*L n + (2/5)*exp (u/2) := by
  have hl := (good hn).large
  have hl' := L_pos n
  unfold band at hlo
  rcases le_total u (L n-1/4) with hu|hu
  · refine (kernel_bound _ _ (chord_range hl' (by norm_num : (0:ℝ)<1/4)
      (by linarith) hu)).trans ?_
    linarith [exp_pos (u/2)]
  · have ht : (7/8)*T n ≤ exp (u/2) := by
      have hh := add_one_le_exp (-(1/8))
      have he : (7:ℝ)/8 ≤ exp (-(1/8)) := by linarith
      calc
        _ ≤ exp (-(1/8)) * T n := mul_le_mul_of_nonneg_right he (T_pos n).le
        _ ≤ _ := by rw [T,← exp_add,Real.exp_le_exp]; linarith
    exact (kernel_abs _ _ _ _).trans (by linarith [(good hn).M_hi])

def slack (n : ℕ) := L n^5 * R n

theorem slack_large (n : ℕ) :
    1 ≤ slack n ∧ L n ≤ slack n ∧ L n^4 ≤ slack n := by
  have hl : 1 ≤ L n := by linarith [L_ge n]
  have hr : 1 ≤ R n := Real.one_le_exp_iff.mpr (by linarith)
  have hs : L n^5 ≤ slack n :=
    le_mul_of_one_le_right (by have := L_pos n; positivity) hr
  have h₁ := (pow_le_pow_right₀ hl (by decide : 4 ≤ 5)).trans hs
  have h₂ := (pow_le_pow_right₀ hl (by decide : 1 ≤ 5)).trans hs
  rw [pow_one] at h₂
  exact ⟨hl.trans h₂,h₂,h₁⟩

theorem slack_small : ∀ᶠ n in atTop, 1000*slack n ≤ exp (band n/2) := by
  filter_upwards [exp_dominates 1000 5 (by norm_num : (0:ℝ)<8)] with n hn
  rw [slack,← mul_assoc,band,show 3*L n/4/2 = L n/8 + L n/4 by ring,exp_add,R]
  exact mul_le_mul_of_nonneg_right hn (exp_pos _).le

theorem W_in_band {n : ℕ} (hn : initial ≤ n) (hc : remCost (n+1) ≤ 1)
    {u : ℝ} (hlo : band n ≤ u) (hhi : u ≤ band (n+1)) :
    ‖W u‖ ≤ 40*slack n + (2/5)*exp (u/2) := by
  have hu : 1 ≤ u := by unfold band at hlo; linarith [L_ge n]
  have htail := tail_local hn hc hu hhi
  have hb : ‖W u‖ ≤ 1 + 6*L (n+1) + ‖raw (n+1) u‖ := by
    have ht : 6*L (n+1)/u ≤ 6*L (n+1) :=
      div_le_self (by linarith [L_ge (n+1)]) hu
    linarith [norm_le_norm_sub_add (W u) (raw (n+1) u)]
  rw [raw_succ,waves_eq hn] at hb
  have hj := (bend_wave n u).trans (J_poly n)
  have hm := (norm_add_le _ _).trans (add_le_add (main_wave_bound hn hlo) hj)
  have h := (norm_add_le _ _).trans (add_le_add (raw_le (le_refl n) u) hm)
  change _ ≤ 3 * slack n + _ at h
  obtain ⟨h₁,h₂,h₃⟩ := slack_large n
  linarith [(L_grow n).2]

theorem waves_bounded_eventually :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u ≥ u₀,
      ‖W u‖ ≤ exp (u/2)/2 ∧ ∀ m, ‖averaged m u‖ ≤ exp (u/2)/2 := by
  have hev : ∀ᶠ n in atTop, initial ≤ n ∧ remCost n ≤ 1 ∧ remAvg n ≤ 1 ∧
      1000*slack n ≤ exp (band n/2) := by
    filter_upwards [eventually_ge_atTop initial,
      remCost_zero.eventually_le_const (by norm_num : (0:ℝ)<1),
      remAvg_zero.eventually_le_const (by norm_num : (0:ℝ)<1),slack_small]
      with n hn hc ha hs using ⟨hn,hc,ha,hs⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  refine ⟨band N,by unfold band; linarith [L_ge N],?_⟩
  intro u hu
  obtain ⟨n,hn,hlo,hhi⟩ := band_top.exists_le_lt_succ hu
  have hu1 : 1 ≤ u := by unfold band at hu; linarith [L_ge N]
  have hi := (hN n hn).1
  have hs : 1000*slack n ≤ exp (u/2) := (hN n hn).2.2.2.trans
    (Real.exp_le_exp.mpr (by linarith))
  have ht := W_in_band hi (hN _ (hn.trans (Nat.le_succ _))).2.1 hlo hhi.le
  have hsl := (slack_large n).1
  refine ⟨by linarith,?_⟩
  intro m
  rcases le_or_gt m n with h|h
  · rw [averaged]
    refine (norm_add_le _ _).trans ?_
    have hb : ‖raw m u‖ ≤ 3*slack n := raw_le h _
    have hq := (smoothEdge_abs (A m) (mesh (L m)) (Q m) u).trans (Q_hi m)
    have hp := (pow_le_pow_left₀ (L_pos m).le (L_mono.monotone h) 4).trans
      (slack_large n).2.2
    linarith
  · have he := (average_error (hi.trans h.le) hu1
      (hhi.le.trans (band_mono.monotone h))).trans (hN m (hn.trans h.le)).2.2.1
    rw [norm_sub_rev] at he
    linarith [norm_le_norm_sub_add (averaged m u) (W u)]

def cutoff : ℝ := waves_bounded_eventually.choose
def x₀ : ℝ := exp cutoff

theorem cutoff_ge : 2 ≤ cutoff := waves_bounded_eventually.choose_spec.1
theorem x₀_ge : 2 ≤ x₀ := by unfold x₀; linarith [add_one_le_exp cutoff,cutoff_ge]
theorem x₀_pos : 0 < x₀ := exp_pos _
theorem log_x₀ : log x₀ = cutoff := log_exp _

theorem W_bound {u : ℝ} (hu : cutoff ≤ u) : ‖W u‖ ≤ exp (u/2)/2 :=
  (waves_bounded_eventually.choose_spec.2 u hu).1

theorem averaged_bound (m : ℕ) {u : ℝ} (hu : cutoff ≤ u) :
    ‖averaged m u‖ ≤ exp (u/2)/2 :=
  (waves_bounded_eventually.choose_spec.2 u hu).2 m

end TLSJoin
