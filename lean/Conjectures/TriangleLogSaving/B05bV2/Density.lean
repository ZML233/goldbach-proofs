import Conjectures.TriangleLogSaving.B05bV2.Bands

/-! The single density used at every scale. -/

noncomputable section
namespace TLSJoin
open MeasureTheory Real Filter Topology Set

def osc (F : ℝ → ℂ) (x : ℝ) : ℝ := 2*(F (log x)).re / √x

def f (x : ℝ) : ℝ :=
  if 2 ≤ x then 1 - (Ici x₀).indicator (osc W) x else 0

def g (x : ℝ) := f x - 1
def prim (x : ℝ) := ∫ t in (1:ℝ)..x, g t

theorem cutoff_le_log {x : ℝ} (hx : x₀ ≤ x) : cutoff ≤ log x := by
  rw [← log_x₀]
  exact log_le_log x₀_pos hx

theorem log_large {x : ℝ} (hx : x₀ ≤ x) : 1 < log x :=
  lt_of_lt_of_le (by linarith [cutoff_ge]) (cutoff_le_log hx)

theorem osc_cont {F : ℝ → ℂ} (hc : ∀ u : ℝ, 1 < u → ContinuousAt F u) :
    ContinuousOn (osc F) (Ici x₀) := by
  intro x hx
  have hp := x₀_pos.trans_le hx
  have hw := (hc _ (log_large hx)).comp (Real.continuousAt_log hp.ne')
  exact ((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hw)).div
    Real.continuous_sqrt.continuousAt (sqrt_pos_of_pos hp).ne').continuousWithinAt

theorem osc_W_cont : ContinuousOn (osc W) (Ici x₀) :=
  osc_cont (fun u hu => (W_continuous (u+1)).continuousAt
    (Icc_mem_nhds hu (by linarith)))

theorem osc_avg_cont (n : ℕ) : ContinuousOn (osc (averaged n)) (Ici x₀) :=
  osc_cont (fun _ _ => (averaged_continuous _).continuousAt)

theorem osc_avg_tendsto {x : ℝ} (hx : x₀ ≤ x) :
    Tendsto (fun n => osc (averaged n) x) atTop (𝓝 (osc W x)) :=
  (((Complex.continuous_re.tendsto _).comp
    (averaged_tendsto (log_large hx).le)).const_mul 2).div_const _

theorem osc_bound {F : ℝ → ℂ} (hb : ∀ {u : ℝ}, cutoff ≤ u → ‖F u‖ ≤ exp (u/2)/2)
    {x : ℝ} (hx : x₀ ≤ x) : |osc F x| ≤ 1 := by
  have hp := x₀_pos.trans_le hx
  have hw := hb (cutoff_le_log hx)
  rw [exp_half,exp_log hp] at hw
  rw [osc,abs_div,abs_of_pos (sqrt_pos_of_pos hp),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (sqrt_pos_of_pos hp)]
  linarith [Complex.abs_re_le_norm (F (log x))]

theorem osc_W_abs {x : ℝ} (hx : x₀ ≤ x) : |osc W x| ≤ 1 :=
  osc_bound W_bound hx

theorem osc_avg_abs (n : ℕ) {x : ℝ} (hx : x₀ ≤ x) : |osc (averaged n) x| ≤ 1 :=
  osc_bound (averaged_bound n) hx

theorem f_zero {x : ℝ} (hx : x < 2) : f x = 0 := by
  rw [f,ite_eq_right hx.not_ge]

theorem f_one {x : ℝ} (hx : 2 ≤ x) (hx' : x < x₀) : f x = 1 := by
  rw [f,ite_eq_left hx,indicator_of_notMem (show x ∉ Ici x₀ from hx'.not_ge),sub_zero]

theorem f_eq {x : ℝ} (hx : x₀ ≤ x) : f x = 1 - osc W x := by
  rw [f,ite_eq_left (x₀_ge.trans hx),indicator_of_mem (show x ∈ Ici x₀ from hx)]

theorem f_le {x : ℝ} (hx : 2 ≤ x) :
    f x = 1 - (Ici x₀).indicator (osc W) x := by rw [f,ite_eq_left hx]

theorem g_eq {x : ℝ} (hx : x₀ ≤ x) : g x = -osc W x := by
  rw [g, f_eq hx]
  ring

theorem f_bounds (x : ℝ) : 0 ≤ f x ∧ f x ≤ 2 := by
  rcases lt_or_ge x 2 with h|h
  · rw [f_zero h]; norm_num
  rcases lt_or_ge x x₀ with h'|h'
  · rw [f_one h h']; norm_num
  rw [f_eq h']
  have hh := abs_le.mp (osc_W_abs h')
  constructor <;> linarith

theorem f_abs (x : ℝ) : |f x| ≤ 2 := by
  rw [abs_of_nonneg (f_bounds x).1]
  exact (f_bounds x).2

theorem g_abs (x : ℝ) : |g x| ≤ 1 := by
  rw [g,abs_le]
  constructor <;> linarith [(f_bounds x).1,(f_bounds x).2]

theorem f_meas : Measurable f := by
  have hh : Measurable ((Ici x₀).indicator (osc W)) :=
    osc_W_cont.measurable_piecewise continuousOn_const measurableSet_Ici
  exact Measurable.ite measurableSet_Ici (measurable_const.sub hh) measurable_const

theorem f_local : LocallyIntegrable f volume :=
  (locallyIntegrable_const (2:ℝ)).mono f_meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact f_abs x)

theorem f_int (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    ((f_local.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem g_int (a b : ℝ) : IntervalIntegrable g volume a b :=
  (f_int a b).sub intervalIntegrable_const

theorem prim_cont : Continuous prim := intervalIntegral.continuous_primitive g_int 1

theorem g_cont : ContinuousOn g (Ici x₀) :=
  osc_W_cont.neg.congr fun _ hx => g_eq hx

theorem osc_int {x : ℝ} (hx : x₀ ≤ x) : IntervalIntegrable (osc W) volume x₀ x :=
  ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hx]
    exact osc_W_cont.mono Icc_subset_Ici_self)

theorem osc_formula {x : ℝ} (hx : x₀ ≤ x) :
    x - 2 - (∫ t in (2:ℝ)..x, f t) = ∫ t in x₀..x, osc W t := by
  have h₁ : (∫ t in (2:ℝ)..x₀, f t) = ∫ _t in (2:ℝ)..x₀, (1:ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le x₀_ge]
    exact fun t ht => f_one ht.1.le ht.2
  have h₂ : (∫ t in x₀..x, f t) = ∫ t in x₀..x, 1 - osc W t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun t ht => f_eq ht.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (f_int 2 x₀) (f_int x₀ x), h₁,h₂,
    intervalIntegral.integral_sub intervalIntegrable_const (osc_int hx),
    intervalIntegral.integral_const, intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

theorem prim_eq {x : ℝ} (hx : x₀ ≤ x) :
    prim x = -1 - ∫ t in x₀..x, osc W t := by
  have h : (∫ t in (1:ℝ)..2, f t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1) (b := 2) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le (by norm_num : (1:ℝ) ≤ 2)]
    exact fun _ ht => f_zero ht.2
  unfold prim g
  rw [intervalIntegral.integral_sub (f_int 1 x) intervalIntegrable_const,
    ← intervalIntegral.integral_add_adjacent_intervals (f_int 1 2) (f_int 2 x),h,
    intervalIntegral.integral_const,smul_eq_mul,← osc_formula hx]
  ring

end TLSJoin
