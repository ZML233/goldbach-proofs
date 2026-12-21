import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Anal
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Defs

noncomputable section
namespace V16
open V17 Filter Finset
open scoped Topology

-- A17Anal's private GammaSeq estimates, with comparison radius 6k.
namespace WidePhase
open Complex

private theorem rightHalfPlaneOpen : IsOpen {w : ℂ | 0 < w.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma log_step {s : ℂ} {d : ℝ} (hs : 0 < s.re)
    (hd : 4 ≤ d) (hn : d ≤ 2 * ‖s‖) :
    ‖log (s+1) - log s - s⁻¹‖ ≤ 8/d - 8/(d+1) := by
  have h0 : s ≠ 0 := by intro he; simp [he] at hs
  have hp : 0 < (1 + s⁻¹).re := by
    rw [add_re, one_re, inv_re]
    exact add_pos_of_pos_of_nonneg one_pos (div_nonneg hs.le (normSq_nonneg _))
  have hl : log (s+1) = log (1 + s⁻¹) + log s := by
    rw [show s + 1 = (1 + s⁻¹)*s by rw [add_mul, one_mul, inv_mul_cancel₀ h0]]
    apply log_mul (slitPlane_ne_zero (Or.inl hp)) h0
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
    constructor <;> linarith
  have hpos : 0 < d := by linarith
  have hi : ‖s⁻¹‖ ≤ 2/d := by
    rw [norm_inv, ← one_div, div_le_div_iff₀ (norm_pos_iff.mpr h0) hpos]; linarith
  have hu : ‖s⁻¹‖ ≤ 1/2 := hi.trans (by rw [div_le_iff₀ hpos]; linarith)
  rw [hl, add_sub_cancel_right]
  refine (norm_log_one_add_sub_self_le (show ‖s⁻¹‖ < 1 by linarith)).trans ?_
  have hv : (1 - ‖s⁻¹‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - ‖s⁻¹‖)]; linarith
  calc
    _ ≤ (2/d)^2 * 2 / 2 := by gcongr; exact inv_nonneg.mpr (by linarith)
    _ ≤ _ := by field_simp; nlinarith

private lemma sum_error {s : ℂ} {k : ℝ} (hs : 0 < s.re)
    (hk : 4 ≤ k) (hi : k ≤ |s.im|) (n : ℕ) :
    ‖log (s+n) - log s - ∑ j ∈ range n, (s+j)⁻¹‖ ≤ 8/k - 8/(k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (n:ℝ) ≤ ‖s+n‖ := by
      apply le_trans _ (re_le_norm (s+n))
      simp; linarith
    have h2 : k ≤ ‖s+n‖ := hi.trans (by simpa using abs_im_le_norm (s+n))
    have hs' : 0 < (s+n).re := by simp; positivity
    have hh := log_step (d := k+n) hs' (by linarith) (by linarith)
    rw [sum_range_succ, Nat.cast_succ, Nat.cast_succ, ← add_assoc, ← add_assoc k]
    convert (norm_add_le _ _).trans (add_le_add ih hh) using 2 <;> ring

private lemma log_close {s b : ℂ} {k : ℝ} (hk : 10 ≤ k)
    (hb : 2*k^2 ≤ |b.im|) (hs : ‖s-b‖ < 6*k) :
    k ≤ |s.im| ∧ ‖log s - log b‖ ≤ 6/k := by
  have hk0 : 0 < k := by linarith
  have H : ∀ x ∈ Metric.ball b (6*k), k^2 ≤ |x.im| := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hi := abs_im_le_norm (x-b)
    rw [sub_im] at hi
    nlinarith [abs_sub_le b.im x.im 0, abs_sub_comm b.im x.im, abs_sub_le b.im 0 x.im,
      show |b.im| ≤ |x.im - b.im| + |x.im| by
        simpa [abs_sub_comm b.im x.im] using abs_sub_le b.im x.im 0]
  have hs' : s ∈ Metric.ball b (6*k) := by rwa [Metric.mem_ball, dist_eq_norm]
  refine ⟨le_trans (by nlinarith) (H s hs'), ?_⟩
  have hl : ∀ x ∈ Metric.ball b (6*k), x ∈ slitPlane := by
    intro x hx
    exact Or.inr (abs_pos.mp ((by positivity : 0 < k^2).trans_le (H x hx)))
  have h1 := (convex_ball b (6*k)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := log) (f' := fun x => x⁻¹) (C := (k^2)⁻¹)
    (fun x hx => (hasDerivAt_log (hl x hx)).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_inv]
      exact inv_anti₀ (by positivity) ((H x hx).trans (abs_im_le_norm x)))
    (Metric.mem_ball_self (by positivity : 0 < 6*k)) hs'
  exact h1.trans ((mul_le_mul_of_nonneg_left hs.le (by positivity : 0 ≤ (k^2)⁻¹)).trans
    (by field_simp; exact le_rfl))

private lemma log_far {s b : ℂ} {k : ℝ} (hk : 4 ≤ k)
    (hs : 0 < s.re) (hb : ‖s-b‖ < 6*k) {n : ℕ}
    (hn : k * (6*k + ‖b‖ + 1) ≤ n) :
    ‖log (s+↑(n+1 : ℕ)) - log n‖ ≤ 1/k := by
  have hk0 : 0 < k := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have h1 := (convex_halfSpace_re_ge n).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := log) (f' := fun x => x⁻¹) (C := (n:ℝ)⁻¹)
    (fun x hx => (hasDerivAt_log (Or.inl (hn0.trans_le hx))).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_inv]
      exact inv_anti₀ hn0 ((show (n:ℝ) ≤ x.re from hx).trans (re_le_norm x)))
    (x := (n:ℂ)) (y := s+↑(n+1 : ℕ)) (by simp) (by simp; linarith)
  apply h1.trans
  rw [Nat.cast_succ, show s + ((n:ℂ) + 1) - n = s + 1 by ring]
  have h2 := norm_sub_norm_le s b
  have h3 := norm_add_le s 1
  rw [norm_one] at h3
  rw [inv_mul_le_iff₀ hn0, ← mul_div_assoc, le_div_iff₀ hk0]
  nlinarith

private def approxLG (b : ℂ) (n : ℕ) (s : ℂ) :=
  s * log n + log (n.factorial:ℂ) - (∑ j ∈ range (n+1), log (s+j)) - s * log b

private lemma approx_deriv (b : ℂ) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (approxLG b n) (log n - (∑ j ∈ range (n+1), (s+j)⁻¹) - log b) s := by
  have hsum : HasDerivAt (fun v : ℂ => ∑ j ∈ range (n+1), log (v+j))
      (∑ j ∈ range (n+1), (s+j)⁻¹) s := by
    apply HasDerivAt.fun_sum
    intro j _
    have hsl : s+j ∈ slitPlane := Or.inl (by simp; positivity)
    simpa only [one_div] using ((hasDerivAt_id' s).add_const (j:ℂ)).clog hsl
  simpa only [one_mul, approxLG] using!
    (((((hasDerivAt_id' s).mul_const (log n)).add_const (log (n.factorial:ℂ))).sub hsum).sub
      ((hasDerivAt_id' s).mul_const (log b)))

private lemma approx_exp (b : ℂ) {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    exp (approxLG b n s) = GammaSeq s n / exp (s * log b) := by
  have hne (j : ℕ) : s+j ≠ 0 :=
    slitPlane_ne_zero (Or.inl (by simp; positivity))
  rw [approxLG, exp_sub, exp_sub, exp_add, Complex.exp_sum, GammaSeq,
    cpow_def_of_ne_zero (by exact_mod_cast hn), mul_comm s (log n),
    exp_log (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial:ℂ) ≠ 0)]
  simp only [exp_log (hne _)]

private lemma approx_diff {k : ℝ} (hk : 10 ≤ k) {b : ℂ} (hb : 2*k^2 ≤ |b.im|)
    {s v : ℂ} (hs : 0 < s.re) (hsb : ‖s-b‖ < 6*k)
    (hv : 0 < v.re) (hvb : ‖v-b‖ < 6*k) {n : ℕ} (hn : k*(6*k + ‖b‖ + 1) ≤ n) :
    ‖approxLG b n v - approxLG b n s‖ ≤ 15/k * ‖v-s‖ := by
  have hk4 : 4 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  let S := {x : ℂ | 0 < x.re} ∩ Metric.ball b (6*k)
  have hc : Convex ℝ S := (convex_halfSpace_re_gt 0).inter (convex_ball b (6*k))
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := S) (x := s) (y := v) (f := approxLG b n) (C := 15/k)
    (f' := fun x : ℂ => log n - (∑ j ∈ range (n+1), (x+j)⁻¹) - log b)
    (fun x hx => (approx_deriv b n hx.1).hasDerivWithinAt) ?_ hc
    ⟨hs, by rwa [Metric.mem_ball, dist_eq_norm]⟩
    ⟨hv, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  intro x hx
  have hr : 0 < x.re := hx.1
  have hx' : ‖x-b‖ < 6*k := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
  obtain ⟨hi,hc'⟩ := log_close hk hb hx'
  have ha := log_far hk4 hr hx' hn
  have hd := sum_error hr hk4 hi (n+1)
  have he : 0 ≤ 8/(k+↑(n+1:ℕ)) := by positivity
  rw [norm_sub_rev] at ha
  have hf := (norm_add_le_of_le ha (norm_add_le_of_le hd hc'))
  have htotal : 1/k + (8/k - 8/(k+↑(n+1:ℕ)) + 6/k) ≤ 15/k := by
    calc
      _ ≤ 1/k + (8/k + 6/k) := by
        exact add_le_add le_rfl (add_le_add (sub_le_self _ he) le_rfl)
      _ = 15/k := by ring
  convert hf.trans htotal using 2
  ring

private lemma exp_approx_limit (G : ℂ → ℂ) (hG : LG G) (b : ℂ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => exp (approxLG b n s)) atTop (𝓝 (exp (G s - s * log b))) := by
  rw [exp_sub, (hG.2 _ hs).2]
  refine ((GammaSeq_tendsto_Gamma s).div_const (exp (s * log b))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn using (approx_exp b hn hs).symm

private lemma LG_deriv (G : ℂ → ℂ) (hG : LG G)
    {k : ℝ} (hk : 10 ≤ k) {b : ℂ} (hb : 2*k^2 ≤ |b.im|)
    {s : ℂ} (hs : 0 < s.re) (hsb : ‖s-b‖ < 6*k) :
    ‖deriv G s - log b‖ ≤ 30/k := by
  have hk0 : 0 < k := by linarith
  let f : ℂ → ℂ := fun v => exp (G v - v * log b - (G s - s * log b))
  have hder : HasDerivAt f (deriv G s - log b) s := by
    simpa only [f, Pi.sub_apply, sub_self, exp_zero, one_mul] using!
      ((((hG.2 _ hs).1.hasDerivAt.sub ((hasDerivAt_id' s).mul_const (log b))).sub_const
        (G s - s * log b)).cexp)
  rw [← hder.deriv]
  apply norm_deriv_le_of_lip' (by positivity)
  filter_upwards [rightHalfPlaneOpen.mem_nhds hs,
    Metric.isOpen_ball.mem_nhds (show s ∈ Metric.ball b (6*k) by rwa [Metric.mem_ball, dist_eq_norm]),
    Metric.ball_mem_nhds s (by norm_num : (0:ℝ) < 1/2)] with v hv hvb hvs
  rw [Metric.mem_ball, dist_eq_norm] at hvb hvs
  have hlim : Tendsto (fun n => exp (approxLG b n v - approxLG b n s)) atTop (𝓝 (f v)) := by
    simpa only [f, exp_sub] using!
      (exp_approx_limit G hG b hv).div (exp_approx_limit G hG b hs) (exp_ne_zero _)
  rw [show f s = 1 by simp [f]]
  apply le_of_tendsto ((hlim.sub_const 1).norm)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (k*(6*k + ‖b‖ + 1)))] with n hn
  have ha := approx_diff hk hb hs hsb hv hvb hn
  have hsmall : 15/k * ‖v-s‖ ≤ 1 :=
    calc
      _ ≤ (15/k) * (1/2) := mul_le_mul_of_nonneg_left hvs.le (by positivity)
      _ ≤ 1 := by field_simp; linarith
  exact (norm_exp_sub_one_le (ha.trans hsmall)).trans
    ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans (by apply le_of_eq; ring))

end WidePhase

-- Complex chain rule adapted from TriangleLogSaving/SM24/Gamma.lean, lines 21–44.
private theorem wide_deriv_theta (G : ℂ → ℂ) (hG : LG G) (u : ℂ) (him : |u.im| < 1/2) :
    deriv (theta G) u =
      (deriv G (1/4+Complex.I*u/2) + deriv G (1/4-Complex.I*u/2))/4
      - (Real.log Real.pi:ℂ)/2 := by
  let A : ℂ → ℂ := fun z => 1/4+Complex.I*z/2
  let B : ℂ → ℂ := fun z => 1/4-Complex.I*z/2
  have hA : HasDerivAt A (Complex.I/2) u := by
    simpa [A] using (((hasDerivAt_id u).const_mul Complex.I).div_const 2).const_add (1/4)
  have hB : HasDerivAt B (-(Complex.I/2)) u := by
    simpa [B, Pi.sub_def] using (hasDerivAt_const u (1/4 : ℂ)).sub
      (((hasDerivAt_id u).const_mul Complex.I).div_const 2)
  have hAp : 0 < (A u).re := by simp [A]; linarith [(abs_lt.mp him).2]
  have hBp : 0 < (B u).re := by simp [B]; linarith [(abs_lt.mp him).1]
  have hGa := ((hG.2 _ hAp).1.hasDerivAt).comp u hA
  have hGb := ((hG.2 _ hBp).1.hasDerivAt).comp u hB
  have hl := (((hasDerivAt_id u).mul_const (Real.log Real.pi:ℂ)).div_const 2)
  have H := (((hGa.sub hGb).div_const (2*Complex.I)).sub hl).deriv
  change deriv (theta G) u = _ at H
  rw [H]
  dsimp [A, B]
  field_simp [Complex.I_ne_zero]
  ring

open Complex in
theorem theta_deriv_bound_wide (G : ℂ → ℂ) (hG : LG G) (K : ℕ) (hK : 10 ≤ (K:ℝ))
    (z : ℂ) (hz : ‖z - (t K : ℂ)‖ < 10 * (K:ℝ)) (hi : |z.im| < 1/2) :
    ‖deriv (theta G) z - (h K : ℂ)‖ ≤ 15 / (K:ℝ) := by
  have hK0 : 0 < (K:ℝ) := by linarith
  let r : ℝ := Real.pi * (K:ℝ)^2
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2 * (K:ℝ)^2 ≤ r := by
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (sq_nonneg _)
  have ht : (t K : ℂ) = 2 * (r:ℂ) := by unfold t r; push_cast; ring
  have hp : 0 < (1/4 + I*z/2).re := by simp; linarith [(abs_lt.mp hi).2]
  have hm : 0 < (1/4 - I*z/2).re := by simp; linarith [(abs_lt.mp hi).1]
  have hu : ‖I * (z - (t K : ℂ)) / 2‖ < 5 * (K:ℝ) := by
    rw [norm_div, norm_mul, norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hq : ‖(1/4:ℂ)‖ = (1/4:ℝ) := by norm_num [norm_div]
  have hp' : ‖1/4 + I*z/2 - (r:ℂ)*I‖ < 6 * (K:ℝ) := by
    rw [show 1/4 + I*z/2 - (r:ℂ)*I = 1/4 + I * (z - (t K : ℂ)) / 2 by rw [ht]; ring]
    apply lt_of_le_of_lt (norm_add_le ..)
    linarith
  have hm' : ‖1/4 - I*z/2 - (r:ℂ)*(-I)‖ < 6 * (K:ℝ) := by
    rw [show 1/4 - I*z/2 - (r:ℂ)*(-I) = 1/4 - I * (z - (t K : ℂ)) / 2 by rw [ht]; ring]
    apply lt_of_le_of_lt (norm_sub_le ..)
    linarith
  have ep := WidePhase.LG_deriv G hG hK (b := (r:ℂ)*I) (by simpa [abs_of_pos hr] using hr') hp hp'
  have em := WidePhase.LG_deriv G hG hK (b := (r:ℂ)*(-I)) (by simpa [abs_of_pos hr] using hr') hm hm'
  have hl : Real.log r = Real.log Real.pi + 2 * h K := by
    unfold r h
    rw [Real.log_mul Real.pi_pos.ne' (by positivity), Real.log_pow]
    norm_num
  rw [log_ofReal_mul hr I_ne_zero, log_I, hl] at ep
  rw [log_ofReal_mul hr (neg_ne_zero.mpr I_ne_zero), log_neg_I, hl] at em
  have H := norm_add_le_of_le ep em
  rw [wide_deriv_theta G hG z hi]
  have H' := div_le_div_of_nonneg_right H (by norm_num : (0:ℝ) ≤ 4)
  rw [← show ‖(4:ℂ)‖ = 4 by norm_num, ← norm_div] at H'
  convert H' using 1
  · congr 1; push_cast; ring
  · norm_num; ring

theorem theta_linear_bound_wide (G : ℂ → ℂ) (hG : LG G) (K : ℕ) (hK : 10 ≤ (K:ℝ))
    (z v : ℂ) (hz : ‖z - (t K : ℂ)‖ < 10 * (K:ℝ)) (hi : |z.im| < 1/2)
    (hv : ‖v - (t K : ℂ)‖ < 10 * (K:ℝ)) (hj : |v.im| < 1/2) :
    ‖theta G z - theta G v - (h K : ℂ)*(z-v)‖ ≤ 15 / (K:ℝ) * ‖z-v‖ := by
  let S := Metric.ball (t K : ℂ) (10 * (K:ℝ)) ∩
    ({x : ℂ | -(1/2) < x.im} ∩ {x : ℂ | x.im < 1/2})
  have hc : Convex ℝ S := (convex_ball (t K : ℂ) (10 * (K:ℝ))).inter
    ((convex_halfSpace_im_gt (-(1/2))).inter (convex_halfSpace_im_lt (1/2)))
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := S)
    (f := fun x => theta G x - (h K : ℂ) * x)
    (f' := fun x => deriv (theta G) x - (h K : ℂ)) (C := 15/(K:ℝ))
    (fun x hx => by
      have hh := (theta_analytic G hG x (abs_lt.mpr hx.2)).differentiableAt.hasDerivAt
      simpa only [mul_one] using!
        (hh.sub ((hasDerivAt_id' x).const_mul (h K : ℂ))).hasDerivWithinAt)
    (fun x hx => theta_deriv_bound_wide G hG K hK x
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx.1) (abs_lt.mpr hx.2))
    hc (x := v) (y := z)
    ⟨by rwa [Metric.mem_ball, dist_eq_norm], abs_lt.mp hj⟩
    ⟨by rwa [Metric.mem_ball, dist_eq_norm], abs_lt.mp hi⟩
  convert hd using 2
  ring


theorem theta_interval_of_bounds (G : ℂ → ℂ) (hG : LG G)
    (K : ℕ) (hK : 51 ≤ (K:ℝ)) (b : ℝ) (hb : interval K b)
    (z : ℂ) (hz : ‖z - (b:ℂ)‖ ≤ 1/4) :
    AnalyticAt ℂ (theta G) z ∧ |(theta G z).im - h K * z.im| ≤ 1 := by
  have hb' : ‖(b:ℂ) - (t K : ℂ)‖ ≤ 7 * (K:ℝ) + 150 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hz' : ‖z - (t K : ℂ)‖ < 10 * (K:ℝ) := by
    linarith [norm_sub_le_norm_sub_add_norm_sub z (b:ℂ) (t K : ℂ)]
  have hi : |z.im| < 1/2 := by
    simpa using (Complex.abs_im_le_norm (z - b)).trans_lt (hz.trans_lt (by norm_num : (1:ℝ)/4 < 1/2))
  refine ⟨theta_analytic G hG z hi, ?_⟩
  have he := theta_linear_bound_wide G hG K (by linarith) z b hz' hi (by linarith) (by simp)
  have hk : 15 / (K:ℝ) ≤ 1 := (div_le_one (by linarith : 0 < (K:ℝ))).mpr (by linarith)
  have H := (Complex.abs_im_le_norm _).trans he
  simp [theta_ofReal_im G hG] at H
  exact H.trans ((mul_le_of_le_one_left (norm_nonneg _) hk).trans (hz.trans (by norm_num)))

theorem theta_interval (G : ℂ → ℂ) (hG : LG G) :
    ∀ᶠ K : ℕ in atTop, ∀ b : ℝ, interval K b → ∀ z : ℂ, ‖z - (b:ℂ)‖ ≤ 1/4 →
      AnalyticAt ℂ (theta G) z ∧ |(theta G z).im - h K * z.im| ≤ 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 51)]
    with K hK using theta_interval_of_bounds G hG K hK

end V16
end
