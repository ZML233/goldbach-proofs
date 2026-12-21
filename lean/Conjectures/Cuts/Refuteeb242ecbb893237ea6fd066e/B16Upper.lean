import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16L2
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Theta
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Model
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Clip
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Rr

noncomputable section
open MeasureTheory Finset Filter Metric V17
open scoped Classical Real
namespace V16

lemma upper_scales {K : ℕ} (hh : 1 ≤ h K) :
    0 < d K ∧ 1 ≤ rad K ∧ h K ≤ (rad K)^2 := by
  have hp : 0 < h K := by linarith
  have hq : 1 ≤ Q K := Nat.le_floor (by
    push_cast
    exact Real.one_le_rpow hh (by norm_num))
  have hq' : 0 < (Q K : ℝ) := by exact_mod_cast hq
  have hq2 : (Q K : ℝ)^2 ≤ h K := by
    calc
      _ ≤ (h K ^ (1/4:ℝ))^2 := pow_le_pow_left₀ (by positivity)
        (Nat.floor_le (by positivity)) _
      _ = h K ^ ((1/4:ℝ)*2) := by rw [← Real.rpow_mul_natCast hp.le]; norm_num
      _ ≤ h K ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
      _ = _ := Real.rpow_one _
  have hd : 0 < d K := inv_pos.mpr hq'
  have hr : 0 < rad K := mul_pos hp hd
  have h2 : h K ≤ (rad K)^2 := by
    rw [rad, d, ← div_eq_mul_inv, div_pow, le_div_iff₀ (by positivity), sq (h K)]
    exact mul_le_mul_of_nonneg_left hq2 hp.le
  exact ⟨hd, by nlinarith, h2⟩

theorem upper_log : ∀ᶠ K : ℕ in atTop, ∀ (G : ℂ → ℂ), LG G → ∀ g a,
    (∀ᵐ x ∂μ K, f G K g x (a:ℝ) ≠ 0) ∧
    Integrable (fun x => (max 0 (-Real.log ‖f G K g x a‖))^2) (μ K) ∧
    (∫ x, (max 0 (-Real.log ‖f G K g x a‖))^2 ∂μ K) ≤ 100000 * (rad K)^2 := by
  filter_upwards [eventually_f_log, h_tendsto.eventually (eventually_ge_atTop 1)] with K hk hh
  intro G hG g a
  obtain ⟨hne, hi, hb⟩ := hk G hG g a
  refine ⟨hne, hi, hb.trans ?_⟩
  have ht : 1 ≤ 100*(16*h K) := by linarith
  have hp : 0 < 100*(16*h K) := by linarith
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hl
  have hsq := pow_le_pow_left₀ (Real.log_nonneg ht)
    (show Real.log (100*(16*h K)) ≤ 2*Real.sqrt (100*(16*h K)) by linarith) 2
  rw [mul_pow, Real.sq_sqrt hp.le] at hsq
  linarith [(upper_scales hh).2.2]

lemma upper_rad_large (D : ℝ) : ∀ᶠ K : ℕ in atTop, 1 ≤ h K ∧
    240 * d K ≤ 1/4 ∧ D ≤ rad K := by
  have ht := (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h_tendsto))
  filter_upwards [h_tendsto.eventually (eventually_ge_atTop 1),
    h_tendsto.eventually (eventually_ge_atTop (D^2)),
    ht.eventually (eventually_ge_atTop 960)] with K hh hD hq
  have hn : (960:ℝ) ≤ Q K := by exact_mod_cast (show 960 ≤ Q K from hq)
  obtain ⟨_,hr,hr'⟩ := upper_scales hh
  refine ⟨hh, ?_, by nlinarith⟩
  rw [d, ← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < (Q K : ℝ))]
  linarith

private lemma upper_exp {r H D : ℝ} (hr : 1 ≤ r) (hH : H ≤ r^2)
    (hD : 0 ≤ D) (hd : D ≤ r) :
    D * H * Real.exp (480*r) * 12 ≤ (100000*r^2) * Real.exp (500*r) := by
  have hp : 0 ≤ r := by linarith
  have he : D ≤ Real.exp (20*r) := by linarith [Real.add_one_le_exp (20*r)]
  calc
    _ ≤ Real.exp (20*r) * r^2 * Real.exp (480*r) * 12 := by
      have hs := mul_le_mul_of_nonneg_left hH hD
      have hw := hs.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le) (by norm_num)
    _ = (12*r^2) * Real.exp (500*r) := by
      rw [show 500*r = 20*r+480*r by ring, Real.exp_add]
      ring
    _ ≤ _ := by gcongr; norm_num

lemma upper_disk {G : ℂ → ℂ} {K : ℕ} {b C : ℝ} (g : ℕ → ℝ)
    (hk : 3 ≤ K) (hh : 1 ≤ h K) (hr : 240 * d K ≤ 1/4)
    (hc : 3 * (C^2 + 4 * Real.exp 2) ≤ rad K)
    (ht : ∀ z : ℂ, ‖z - (b:ℂ)‖ ≤ 1/4 →
      AnalyticAt ℂ (theta G) z ∧ |(theta G z).im - h K * z.im| ≤ 1)
    (hf : ∀ z : ℂ, ‖z - (b:ℂ)‖ ≤ 1/4 → AnalyticAt ℂ (rr K) z ∧ ‖rr K z‖ ≤ C) :
    ∃ V : X K → ℝ, Measurable V ∧ (∀ x, 0 ≤ V x) ∧
      (∀ x z, ‖z - (b:ℂ)‖ ≤ 220 * d K → ‖f G K g x z‖ ≤ V x) ∧
      Integrable (fun x => V x ^ 2) (μ K) ∧
      (∫ x, V x ^ 2 ∂μ K) ≤ (100000 * rad K ^ 2) * Real.exp (500 * rad K) := by
  let D := 3 * (C^2 + 4 * Real.exp 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hh' : 0 ≤ h K := by linarith
  obtain ⟨hd, hrad, hs⟩ := upper_scales hh
  let W := fun (x : X K) (w : ℂ) => f G K g x ((b:ℂ) + w)
  have hz (w : ℂ) (hw : ‖w‖ ≤ 240 * d K) : ‖(b:ℂ) + w - (b:ℂ)‖ ≤ 1/4 := by
    rw [add_sub_cancel_left]
    exact hw.trans hr
  have ha (x : X K) (w : ℂ) (hw : ‖w‖ ≤ 240 * d K) : AnalyticAt ℂ (W x) w :=
    (F_analyticAt G K (xg K x g) _ (hf _ (hz _ hw)).1 (ht _ (hz _ hw)).1).comp
      (analyticAt_const.add analyticAt_id)
  have hq (w : ℂ) (hw : ‖w‖ = 240 * d K) :=
    f_moment hk g _ (ht _ (hz w hw.le)).2 (hf _ (hz w hw.le)).2
  have hV (w : ℂ) (hw : ‖w‖ = 240 * d K) :
      (∫ x, ‖W x w‖ ^ 2 ∂μ K) ≤ D * h K * Real.exp (480 * rad K) := by
    refine (hq w hw).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hD hh'))
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, rad]
    linarith only [mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm w).trans hw.le) hh']
  obtain ⟨V,hm,hn,hv,hi,hb⟩ := exists_disk_majorant_of_radius (μ K) W
    (a := 220 * d K) (b := 240 * d K) (by positivity) (by linarith)
    (fun w _ => (continuous_f_x G K g _).measurable) ha (fun w hw => (hq w hw).1) hV
  refine ⟨V,hm,hn,?_,hi,?_⟩
  · intro x z hz'
    simpa only [W, add_sub_cancel] using hv x (z - (b:ℂ)) hz'
  · rw [show 240 * d K / (240 * d K - 220 * d K) = 12 by
      field_simp; ring] at hb
    exact hb.trans (upper_exp hrad hs hD hc)

private lemma upper_budget {r : ℝ} (hr : 1 ≤ r) :
    4 * (1 + (Real.log (5/4))⁻¹ ^ 2 *
      ((Real.log (Real.exp (500 * r))) ^ 2 + 100000 * r^2 + 100000 * r^2)) ≤
        10^12 * r^2 := by
  have hl : (1:ℝ)/5 ≤ Real.log (5/4) := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((5:ℝ)/4)⁻¹)
    rw [Real.log_inv] at he
    linarith
  have hi : (Real.log (5/4))⁻¹ ≤ 5 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < Real.log (5/4))]
    linarith
  rw [Real.log_exp]
  have hq := pow_le_pow_left₀ jensen_rect_const_pos.le hi 2
  have hu := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ (500*r)^2 + 100000*r^2 + 100000*r^2 by positivity)
  nlinarith only [hu, show 1 ≤ r^2 by nlinarith]

lemma upper_jensen {K : ℕ} {b V : ℝ} {G : ℂ → ℂ} {x : X K} {s : Finset ℂ}
    (hh : 1 ≤ h K) (hs : covers G K x s)
    (ha : AnalyticOnNhd ℂ (F G K x) (closedBall (b:ℂ) (220*d K)))
    (hne : F G K x b ≠ 0)
    (hv : 0 ≤ V) (hb : ∀ z, ‖z - (b:ℂ)‖ ≤ 220 * d K → ‖F G K x z‖ ≤ V) :
    (∑ z ∈ s with |z.re-b| ≤ 100*d K, (ordZ G K x z:ℝ)) ≤
      jBound (Real.exp (500 * rad K)) V (max 0 (-Real.log ‖F G K x b‖)) := by
  obtain ⟨hd, hr, _⟩ := upper_scales hh
  have hh' : 0 < h K := by linarith
  have hs' : ∀ z ∈ s.filter (fun z => |z.re-b| ≤ 100*d K),
      z ∈ closedBall (b:ℂ) (176*d K) := by
    intro z hz
    obtain ⟨hz', hx⟩ := mem_filter.mp hz
    have hy := covers_im hh hs hz'
    rw [abs_mul, abs_of_pos hh'] at hy
    have hy' : |z.im| ≤ d K := le_of_mul_le_mul_left (hy.trans hr) hh'
    rw [mem_closedBall, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith
  have hj := jensen_sum_le (by positivity : 0 < 176*d K) (by linarith : 176*d K < 220*d K)
    ha (norm_pos_iff.mpr hne) (M := max 1 V)
    (fun z hz => (hb z (by rw [mem_sphere, dist_eq_norm] at hz; exact hz.le)).trans
      (le_max_right _ _)) hs'
  have he : 220*d K / (176*d K) = 5/4 := by field_simp; ring
  rw [he, div_eq_inv_mul, sub_eq_add_neg] at hj
  refine hj.trans (le_add_of_nonneg_of_le zero_le_one ?_)
  apply mul_le_mul_of_nonneg_left _ jensen_rect_const_pos.le
  exact add_le_add (logMax_le (Real.one_le_exp_iff.mpr (by linarith)) hv) (le_max_right _ _)

theorem upper_count (G : ℂ → ℂ) (hG : LG G) :
    ∀ᶠ K : ℕ in atTop, Count G K := by
  obtain ⟨C, _, hrr⟩ := rr_interval
  filter_upwards [hrr, theta_interval G hG, eventually_ge_atTop 3, upper_log,
    upper_rad_large (3 * (C^2 + 4 * Real.exp 2))] with K hR ht hk hl hh'
  intro g b hb
  obtain ⟨hh,hr,hc⟩ := hh'
  obtain ⟨hne, hni, hn⟩ := hl G hG g b
  obtain ⟨V, hm, hv, hbv, hvi, hvm⟩ := upper_disk g hk hh hr hc (ht b hb) (hR b hb)
  obtain ⟨hd, hrad, _⟩ := upper_scales hh
  let N := fun x => max 0 (-Real.log ‖f G K g x b‖)
  have hnm : Measurable N :=
    measurable_const.max (continuous_f_x G K g b).measurable.norm.log.neg
  have he : 1 ≤ Real.exp (500 * rad K) := Real.one_le_exp_iff.mpr (by linarith)
  obtain ⟨hjm, hji, hj⟩ := jBound_int he (by positivity : 0 ≤ 100000 * rad K^2)
    hm hnm hvi hni hvm hn
  refine ⟨fun x => jBound (Real.exp (500 * rad K)) (V x) (N x),
    ((memLp_two_iff_integrable_sq hjm.aestronglyMeasurable).mpr hji).integrable (by norm_num),
    hji, hj.trans (upper_budget hrad), ?_⟩
  filter_upwards [hne] with x hx
  intro s hs
  refine upper_jensen hh hs ?_ hx (hv x) (hbv x)
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hz' : ‖z - (b:ℂ)‖ ≤ 1/4 := by linarith
  exact F_analyticAt G K _ z (hR b hb z hz').1 (ht b hb z hz').1

end V16
end

