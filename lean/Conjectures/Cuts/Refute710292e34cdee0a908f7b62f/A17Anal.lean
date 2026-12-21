import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Window

section Sourcetheta
noncomputable section
namespace V17
open Filter Finset
open scoped Topology

-- Adapted from TriangleLogSaving/SM23.lean, lines 38–105.
private theorem v17lg_isOpen : IsOpen {w : ℂ | 0 < w.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem v17lg_conj (G : ℂ → ℂ) (hG : LG G) (w : ℂ) (hw : 0 < w.re) :
    G ((starRingEnd ℂ) w) = (starRingEnd ℂ) (G w) := by
  obtain ⟨h14, hH⟩ := hG
  let Gs : ℂ → ℂ := fun w => (starRingEnd ℂ) (G ((starRingEnd ℂ) w))
  let h : ℂ → ℂ := fun w => G w - Gs w
  have hGs : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Gs w := by
    intro w hw
    have h1 : DifferentiableAt ℂ G ((starRingEnd ℂ) w) := (hH _ (by simpa using hw)).1
    have h2 := h1.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableAt
  have hd : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ h w := fun w hw => (hH w hw).1.sub (hGs w hw)
  have hexp : ∀ w : ℂ, 0 < w.re → Complex.exp (h w) = 1 := by
    intro w hw
    have h1 : Complex.exp (Gs w) = Complex.Gamma w := by
      show Complex.exp ((starRingEnd ℂ) (G ((starRingEnd ℂ) w))) = _
      rw [Complex.exp_conj, (hH _ (by simpa using hw)).2, Complex.Gamma_conj, Complex.conj_conj]
    show Complex.exp (G w - Gs w) = 1
    rw [Complex.exp_sub, h1, (hH w hw).2]
    exact div_self (Complex.Gamma_ne_zero_of_re_pos hw)
  have hderiv : ∀ w : ℂ, 0 < w.re → deriv h w = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => Complex.exp (h x)) (Complex.exp (h w) * deriv h w) w :=
      (hd w hw).hasDerivAt.cexp
    have h2 : (fun x => Complex.exp (h x)) =ᶠ[nhds w] fun _ => (1:ℂ) := by
      filter_upwards [v17lg_isOpen.mem_nhds hw] with x hx using hexp x hx
    have h3 : HasDerivAt (fun x => Complex.exp (h x)) 0 w :=
      (hasDerivAt_const w (1:ℂ)).congr_of_eventuallyEq h2
    have h4 := h1.unique h3
    rw [hexp w hw, one_mul] at h4
    exact h4
  have hconv : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hquarter : (0:ℝ) < ((1/4:ℂ)).re := by norm_num
  have hconst : h w = h (1/4) :=
    v17lg_isOpen.is_const_of_deriv_eq_zero hconv
      (fun x hx => (hd x hx).differentiableWithinAt) (fun x hx => hderiv x hx) hw hquarter
  have hz : h (1/4) = 0 := by
    show G (1/4) - (starRingEnd ℂ) (G ((starRingEnd ℂ) (1/4))) = 0
    have : (starRingEnd ℂ) (1/4:ℂ) = 1/4 := by
      rw [map_div₀]; simp [Complex.conj_ofNat]
    rw [this, h14, Complex.conj_ofReal, sub_self]
  have h5 : G w - (starRingEnd ℂ) (G ((starRingEnd ℂ) w)) = 0 := by
    have := hconst; rw [hz] at this; exact this
  have h6 := congrArg (starRingEnd ℂ) (sub_eq_zero.mp h5)
  rw [Complex.conj_conj] at h6
  exact h6.symm

private theorem v17lg_th_eq (G : ℂ → ℂ) (hG : LG G) (u : ℝ) :
    theta G (u:ℂ) = (((G (1/4+Complex.I*(u:ℂ)/2)).im - u*Real.log Real.pi/2 : ℝ) : ℂ) := by
  have hc : (1/4-Complex.I*(u:ℂ)/2) = (starRingEnd ℂ) (1/4+Complex.I*(u:ℂ)/2) := by
    apply Complex.ext <;> simp [Complex.conj_ofNat]; ring
  have hre : 0 < (1/4+Complex.I*(u:ℂ)/2).re := by simp
  have h1 := v17lg_conj G hG _ hre
  simp only [theta]
  rw [hc, h1]
  generalize G (1/4+Complex.I*(u:ℂ)/2) = a
  have h2 : a - (starRingEnd ℂ) a = 2*Complex.I*(a.im:ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [h2]
  have hI : (2*Complex.I) ≠ 0 := by simp
  rw [mul_div_cancel_left₀ _ hI]
  push_cast; ring

theorem theta_ofReal_im (G : ℂ → ℂ) (hG : LG G) (u : ℝ) : (theta G (u:ℂ)).im = 0 := by
  rw [v17lg_th_eq G hG u, Complex.ofReal_im]

-- Adapted from TriangleLogSaving/SM12/Remainder.lean, lines 11–27.
theorem theta_analytic (G : ℂ → ℂ) (hG : LG G) (z : ℂ)
    (him : |z.im| < 1/2) : AnalyticAt ℂ (theta G) z := by
  have hG' {w : ℂ} (hw : 0 < w.re) : AnalyticAt ℂ G w := by
    have hd : DifferentiableOn ℂ G {v : ℂ | 0 < v.re} :=
      fun v hv => (hG.2 v hv).1.differentiableWithinAt
    exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
  obtain ⟨h₁, h₂⟩ := abs_lt.mp him
  have hp : AnalyticAt ℂ (fun v => G (1/4+Complex.I*v/2)) z := by
    have h : AnalyticAt ℂ G (1/4+Complex.I*z/2) := hG' (by simp; linarith)
    have hh : AnalyticAt ℂ (fun v : ℂ => 1/4+Complex.I*v/2) z := by fun_prop
    exact AnalyticAt.comp (f := fun v : ℂ => 1/4+Complex.I*v/2) (g := G) (x := z) h hh
  have hm : AnalyticAt ℂ (fun v => G (1/4-Complex.I*v/2)) z := by
    have h : AnalyticAt ℂ G (1/4-Complex.I*z/2) := hG' (by simp; linarith)
    have hh : AnalyticAt ℂ (fun v : ℂ => 1/4-Complex.I*v/2) z := by fun_prop
    exact AnalyticAt.comp (f := fun v : ℂ => 1/4-Complex.I*v/2) (g := G) (x := z) h hh
  unfold theta
  exact ((hp.sub hm).div_const).sub ((analyticAt_id.mul analyticAt_const).div_const)

namespace Phase
open Complex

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

private lemma log_close {s b : ℂ} {k : ℝ} (hk : 4 ≤ k)
    (hb : 2*k^2 ≤ |b.im|) (hs : ‖s-b‖ < k) :
    k ≤ |s.im| ∧ ‖log s - log b‖ ≤ 1/k := by
  have hk0 : 0 < k := by linarith
  have H : ∀ x ∈ Metric.ball b k, k^2 ≤ |x.im| := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hi := abs_im_le_norm (x-b)
    rw [sub_im] at hi
    nlinarith [abs_sub_le b.im x.im 0, abs_sub_comm b.im x.im, abs_sub_le b.im 0 x.im,
      show |b.im| ≤ |x.im - b.im| + |x.im| by
        simpa [abs_sub_comm b.im x.im] using abs_sub_le b.im x.im 0]
  have hs' : s ∈ Metric.ball b k := by rwa [Metric.mem_ball, dist_eq_norm]
  refine ⟨le_trans (by nlinarith) (H s hs'), ?_⟩
  have hl : ∀ x ∈ Metric.ball b k, x ∈ slitPlane := by
    intro x hx
    exact Or.inr (abs_pos.mp ((by positivity : 0 < k^2).trans_le (H x hx)))
  have h1 := (convex_ball b k).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := log) (f' := fun x => x⁻¹) (C := (k^2)⁻¹)
    (fun x hx => (hasDerivAt_log (hl x hx)).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_inv]
      exact inv_anti₀ (by positivity) ((H x hx).trans (abs_im_le_norm x)))
    (Metric.mem_ball_self hk0) hs'
  exact h1.trans ((mul_le_mul_of_nonneg_left hs.le (by positivity : 0 ≤ (k^2)⁻¹)).trans
    (by field_simp; exact le_rfl))

private lemma log_far {s b : ℂ} {k : ℝ} (hk : 4 ≤ k)
    (hs : 0 < s.re) (hb : ‖s-b‖ < k) {n : ℕ}
    (hn : k * (k + ‖b‖ + 1) ≤ n) :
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
    {s v : ℂ} (hs : 0 < s.re) (hsb : ‖s-b‖ < k)
    (hv : 0 < v.re) (hvb : ‖v-b‖ < k) {n : ℕ} (hn : k*(k + ‖b‖ + 1) ≤ n) :
    ‖approxLG b n v - approxLG b n s‖ ≤ 10/k * ‖v-s‖ := by
  have hk4 : 4 ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  let S := {x : ℂ | 0 < x.re} ∩ Metric.ball b k
  have hc : Convex ℝ S := (convex_halfSpace_re_gt 0).inter (convex_ball b k)
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := S) (x := s) (y := v) (f := approxLG b n) (C := 10/k)
    (f' := fun x : ℂ => log n - (∑ j ∈ range (n+1), (x+j)⁻¹) - log b)
    (fun x hx => (approx_deriv b n hx.1).hasDerivWithinAt) ?_ hc
    ⟨hs, by rwa [Metric.mem_ball, dist_eq_norm]⟩
    ⟨hv, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  intro x hx
  have hr : 0 < x.re := hx.1
  have hx' : ‖x-b‖ < k := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
  obtain ⟨hi,hc'⟩ := log_close hk4 hb hx'
  have ha := log_far hk4 hr hx' hn
  have hd := sum_error hr hk4 hi (n+1)
  have he : 0 ≤ 8/(k+↑(n+1:ℕ)) := by positivity
  rw [norm_sub_rev] at ha
  have hf := (norm_add_le_of_le ha (norm_add_le_of_le hd hc'))
  have htotal : 1/k + (8/k - 8/(k+↑(n+1:ℕ)) + 1/k) ≤ 10/k := by
    calc
      _ ≤ 1/k + (8/k + 1/k) := by
        exact add_le_add le_rfl (add_le_add (sub_le_self _ he) le_rfl)
      _ = 10/k := by ring
  convert hf.trans htotal using 2
  ring

private lemma exp_approx_limit (G : ℂ → ℂ) (hG : LG G) (b : ℂ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => exp (approxLG b n s)) atTop (𝓝 (exp (G s - s * log b))) := by
  rw [exp_sub, (hG.2 _ hs).2]
  refine ((GammaSeq_tendsto_Gamma s).div_const (exp (s * log b))).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn using (approx_exp b hn hs).symm

private lemma LG_deriv (G : ℂ → ℂ) (hG : LG G)
    {k : ℝ} (hk : 10 ≤ k) {b : ℂ} (hb : 2*k^2 ≤ |b.im|)
    {s : ℂ} (hs : 0 < s.re) (hsb : ‖s-b‖ < k) :
    ‖deriv G s - log b‖ ≤ 20/k := by
  have hk0 : 0 < k := by linarith
  let f : ℂ → ℂ := fun v => exp (G v - v * log b - (G s - s * log b))
  have hder : HasDerivAt f (deriv G s - log b) s := by
    simpa only [f, Pi.sub_apply, sub_self, exp_zero, one_mul] using!
      ((((hG.2 _ hs).1.hasDerivAt.sub ((hasDerivAt_id' s).mul_const (log b))).sub_const
        (G s - s * log b)).cexp)
  rw [← hder.deriv]
  apply norm_deriv_le_of_lip' (by positivity)
  filter_upwards [v17lg_isOpen.mem_nhds hs,
    Metric.isOpen_ball.mem_nhds (show s ∈ Metric.ball b k by rwa [Metric.mem_ball, dist_eq_norm]),
    Metric.ball_mem_nhds s zero_lt_one] with v hv hvb hvs
  rw [Metric.mem_ball, dist_eq_norm] at hvb hvs
  have hlim : Tendsto (fun n => exp (approxLG b n v - approxLG b n s)) atTop (𝓝 (f v)) := by
    simpa only [f, exp_sub] using!
      (exp_approx_limit G hG b hv).div (exp_approx_limit G hG b hs) (exp_ne_zero _)
  rw [show f s = 1 by simp [f]]
  apply le_of_tendsto ((hlim.sub_const 1).norm)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (k*(k + ‖b‖ + 1)))] with n hn
  have ha := approx_diff hk hb hs hsb hv hvb hn
  have hsmall : 10/k * ‖v-s‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hk0).mpr hk)).trans hvs.le
  exact (norm_exp_sub_one_le (ha.trans hsmall)).trans
    ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans (by apply le_of_eq; ring))

end Phase

-- Complex chain rule adapted from TriangleLogSaving/SM24/Gamma.lean, lines 21–44.
private theorem v17lg_deriv_theta (G : ℂ → ℂ) (hG : LG G) (u : ℂ) (him : |u.im| < 1/2) :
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
theorem theta_deriv_bound (G : ℂ → ℂ) (hG : LG G) (K : ℕ) (hK : 10 ≤ (K:ℝ))
    (z : ℂ) (hz : ‖z - (t K : ℂ)‖ < K) (hi : |z.im| < 1/2) :
    ‖deriv (theta G) z - (h K : ℂ)‖ ≤ 10 / (K:ℝ) := by
  have hK0 : 0 < (K:ℝ) := by linarith
  let r : ℝ := Real.pi * (K:ℝ)^2
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2 * (K:ℝ)^2 ≤ r := by
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (sq_nonneg _)
  have ht : (t K : ℂ) = 2 * (r:ℂ) := by unfold t r; push_cast; ring
  have hp : 0 < (1/4 + I*z/2).re := by simp; linarith [(abs_lt.mp hi).2]
  have hm : 0 < (1/4 - I*z/2).re := by simp; linarith [(abs_lt.mp hi).1]
  have hu : ‖I * (z - (t K : ℂ)) / 2‖ < (K:ℝ)/2 := by
    rw [norm_div, norm_mul, norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hq : ‖(1/4:ℂ)‖ = (1/4:ℝ) := by norm_num [norm_div]
  have hp' : ‖1/4 + I*z/2 - (r:ℂ)*I‖ < (K:ℝ) := by
    rw [show 1/4 + I*z/2 - (r:ℂ)*I = 1/4 + I * (z - (t K : ℂ)) / 2 by rw [ht]; ring]
    apply lt_of_le_of_lt (norm_add_le ..)
    linarith
  have hm' : ‖1/4 - I*z/2 - (r:ℂ)*(-I)‖ < (K:ℝ) := by
    rw [show 1/4 - I*z/2 - (r:ℂ)*(-I) = 1/4 - I * (z - (t K : ℂ)) / 2 by rw [ht]; ring]
    apply lt_of_le_of_lt (norm_sub_le ..)
    linarith
  have ep := Phase.LG_deriv G hG hK (b := (r:ℂ)*I) (by simpa [abs_of_pos hr] using hr') hp hp'
  have em := Phase.LG_deriv G hG hK (b := (r:ℂ)*(-I)) (by simpa [abs_of_pos hr] using hr') hm hm'
  have hl : Real.log r = Real.log Real.pi + 2 * h K := by
    unfold r h
    rw [Real.log_mul Real.pi_pos.ne' (by positivity), Real.log_pow]
    norm_num
  rw [log_ofReal_mul hr I_ne_zero, log_I, hl] at ep
  rw [log_ofReal_mul hr (neg_ne_zero.mpr I_ne_zero), log_neg_I, hl] at em
  have H := norm_add_le_of_le ep em
  rw [v17lg_deriv_theta G hG z hi]
  have H' := div_le_div_of_nonneg_right H (by norm_num : (0:ℝ) ≤ 4)
  rw [← show ‖(4:ℂ)‖ = 4 by norm_num, ← norm_div] at H'
  convert H' using 1
  · congr 1; push_cast; ring
  · norm_num; ring

theorem theta_linear_bound (G : ℂ → ℂ) (hG : LG G) (K : ℕ) (hK : 10 ≤ (K:ℝ))
    (z v : ℂ) (hz : ‖z - (t K : ℂ)‖ < K) (hi : |z.im| < 1/2)
    (hv : ‖v - (t K : ℂ)‖ < K) (hj : |v.im| < 1/2) :
    ‖theta G z - theta G v - (h K : ℂ)*(z-v)‖ ≤ 10 / (K:ℝ) * ‖z-v‖ := by
  let S := Metric.ball (t K : ℂ) (K:ℝ) ∩
    ({x : ℂ | -(1/2) < x.im} ∩ {x : ℂ | x.im < 1/2})
  have hc : Convex ℝ S := (convex_ball (t K : ℂ) (K:ℝ)).inter
    ((convex_halfSpace_im_gt (-(1/2))).inter (convex_halfSpace_im_lt (1/2)))
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := S)
    (f := fun x => theta G x - (h K : ℂ) * x)
    (f' := fun x => deriv (theta G) x - (h K : ℂ)) (C := 10/(K:ℝ))
    (fun x hx => by
      have hh := (theta_analytic G hG x (abs_lt.mpr hx.2)).differentiableAt.hasDerivAt
      simpa only [mul_one] using!
        (hh.sub ((hasDerivAt_id' x).const_mul (h K : ℂ))).hasDerivWithinAt)
    (fun x hx => theta_deriv_bound G hG K hK x
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx.1) (abs_lt.mpr hx.2))
    hc (x := v) (y := z)
    ⟨by rwa [Metric.mem_ball, dist_eq_norm], abs_lt.mp hj⟩
    ⟨by rwa [Metric.mem_ball, dist_eq_norm], abs_lt.mp hi⟩
  convert hd using 2
  ring


private theorem v17lg_center_dist (K : ℕ) (hK : 400 ≤ (K:ℝ))
    (x : ℝ) (hx : t K - 100 ≤ x) (hx' : x ≤ t K + (K:ℝ)/4) :
    ‖(x:ℂ) - (t K : ℂ)‖ ≤ (K:ℝ)/4 := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem theta_local_of_bounds (G : ℂ → ℂ) (hG : LG G)
    (K : ℕ) (hK : 400 ≤ (K:ℝ)) (hh : 20 ≤ h K)
    (x : ℝ) (hx : t K - 100 ≤ x) (hx' : x ≤ t K + (K:ℝ)/4)
    (w : ℂ) (hw : ‖w‖ ≤ 7) :
    let z := (x:ℂ) + w / (h K : ℂ)
    AnalyticAt ℂ (theta G) z ∧
    ‖deriv (theta G) z - (h K : ℂ)‖ ≤ 10 / (K:ℝ) ∧
    ‖theta G z - theta G x - w‖ ≤ 70 / ((K:ℝ) * h K) := by
  let z := (x:ℂ) + w / (h K : ℂ)
  have hK' : 10 ≤ (K:ℝ) := by linarith
  have hK0 : 0 < (K:ℝ) := by linarith
  have hh0 : 0 < h K := by linarith
  have hh' : (h K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  have hzx : z - x = w / (h K : ℂ) := by unfold z; ring
  have hz₁ : ‖z - x‖ ≤ 7 / h K := by
    rw [hzx, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0]
    exact div_le_div_of_nonneg_right hw hh0.le
  have hz₂ : ‖z - x‖ < 1/2 := hz₁.trans_lt (by rw [div_lt_iff₀ hh0]; linarith)
  have hi : |z.im| < 1/2 := by
    simpa using (Complex.abs_im_le_norm (z - x)).trans_lt hz₂
  have hd := v17lg_center_dist K hK x hx hx'
  have hz : ‖z - (t K : ℂ)‖ < K := by
    linarith [norm_sub_le_norm_sub_add_norm_sub z (x:ℂ) (t K : ℂ)]
  refine ⟨theta_analytic G hG z hi, theta_deriv_bound G hG K hK' z hz hi, ?_⟩
  have he := theta_linear_bound G hG K hK' z x hz hi (by linarith) (by simp)
  rw [show (h K : ℂ)*(z - x) = w by rw [hzx, mul_div_cancel₀ _ hh']] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hz₁ (by positivity : 0 ≤ 10 / (K:ℝ))).trans
    (by apply le_of_eq; ring))

theorem theta_local (G : ℂ → ℂ) (hG : LG G) :
    ∀ᶠ K : ℕ in atTop, ∀ x : ℝ, t K - 100 ≤ x → x ≤ t K + (K:ℝ)/4 →
      ∀ w : ℂ, ‖w‖ ≤ 7 →
      let z := (x:ℂ) + w / (h K : ℂ)
      AnalyticAt ℂ (theta G) z ∧
      ‖deriv (theta G) z - (h K : ℂ)‖ ≤ 10 / (K:ℝ) ∧
      ‖theta G z - theta G x - w‖ ≤ 70 / ((K:ℝ) * h K) := by
  have hh : Tendsto h atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 400),
    hh.eventually (eventually_ge_atTop 20)] with K hK h1 using theta_local_of_bounds G hG K hK h1

theorem theta_real_linear (G : ℂ → ℂ) (hG : LG G)
    (K : ℕ) (hK : 400 ≤ (K:ℝ)) (x y : ℝ)
    (hx : t K - 100 ≤ x) (hx' : x ≤ t K + (K:ℝ)/4)
    (hy : t K - 100 ≤ y) (hy' : y ≤ t K + (K:ℝ)/4) :
    ‖theta G x - theta G y - (h K : ℂ)*((x:ℂ)-y)‖ ≤ 10 / (K:ℝ) * |x-y| := by
  have h1 := v17lg_center_dist K hK x hx hx'
  have h2 := v17lg_center_dist K hK y hy hy'
  have he := theta_linear_bound G hG K (by linarith) x y (by linarith) (by simp)
    (by linarith) (by simp)
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_sub] at he

end V17
end
end Sourcetheta

section Sourcerr
noncomputable section
open Filter Finset
open scoped Classical ComplexConjugate Topology
namespace V17

/- Local version of the analytic composition and compactness argument of
   Conjectures.TriangleLogSaving.SM23 (analyticAt_Rr, p3x_Rr).
   The disk estimate below lets the left endpoint extend to t - 100. -/
namespace RR17

def scale (z : ℂ) := z / (2 * (Real.pi : ℂ))
def shift (K : ℕ) (z : ℂ) := scale z ^ (1/2 : ℂ) - (K : ℂ)
def ratio (p : ℂ) :=
  Complex.cos (2 * (Real.pi : ℂ) * (p^2 - p - 1/16)) /
    Complex.cos (2 * (Real.pi : ℂ) * p)
def coeff (p : ℂ) :=
  if p = 1/4 ∨ p = 3/4 then (1/2 : ℂ) else ratio p

lemma disk (K : ℕ) (hK : 400 ≤ (K : ℝ)) (hh : 1 ≤ h K)
    (a : ℝ) (ha : t K - 100 ≤ a) (hb : a ≤ t K + K / 4)
    (w : ℂ) (hw : ‖w‖ ≤ 7) :
    ‖(a : ℂ) + w / (h K : ℂ) - (t K : ℂ)‖ ≤ (K : ℝ) / 2 := by
  have ha' : ‖(a : ℂ) - (t K : ℂ)‖ ≤ (K : ℝ) / 4 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hw' : ‖w / (h K : ℂ)‖ ≤ 7 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < h K),
      div_le_iff₀ (by linarith : 0 < h K)]
    linarith
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

lemma small (K : ℕ) (hK : 400 ≤ (K : ℝ)) (z : ℂ)
    (hz : ‖z - (t K : ℂ)‖ ≤ (K : ℝ) / 2) :
    1 ≤ (scale z).re ∧ ‖shift K z‖ ≤ 1/8 := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdiff : ‖scale z - (K : ℂ)^2‖ ≤ (K : ℝ) / 8 := by
    have he : scale z - (K : ℂ)^2 = (z - (t K : ℂ)) / (2 * (Real.pi : ℂ)) := by
      unfold scale t
      push_cast
      field_simp
    rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hr := (Complex.abs_re_le_norm _).trans hdiff
  rw [show (K : ℂ)^2 = (((K : ℝ)^2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.sub_re, Complex.ofReal_re, abs_le] at hr
  refine ⟨by nlinarith [hr.1], ?_⟩
  let s := scale z ^ (1/2 : ℂ)
  have hs : 0 ≤ s.re := by
    dsimp [s]
    rw [one_div, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hsq : s^2 = scale z := by
    dsimp [s]
    rw [one_div]
    exact Complex.cpow_ofNat_inv_pow _ 2
  have hplus : (K : ℝ) ≤ ‖s + (K : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hs]
  have hprod : ‖s - (K : ℂ)‖ * ‖s + (K : ℂ)‖ ≤ (K : ℝ) / 8 := by
    rw [← norm_mul, show (s - (K : ℂ)) * (s + (K : ℂ)) = s^2 - (K : ℂ)^2 by ring, hsq]
    exact hdiff
  change ‖s - (K : ℂ)‖ ≤ 1/8
  apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < K)
  exact (mul_le_mul_of_nonneg_left hplus (norm_nonneg _)).trans (by linarith)

lemma avoid {p : ℂ} (hp : ‖p‖ < 1/4) : ¬ (p = 1/4 ∨ p = 3/4) := by
  rintro (rfl | rfl) <;> norm_num [norm_div, Complex.norm_ofNat] at hp

lemma den {p : ℂ} (hp : ‖p‖ < 1/4) :
    Complex.cos (2 * (Real.pi : ℂ) * p) ≠ 0 := by
  have h : ‖2 * (Real.pi : ℂ) * p‖ < Real.pi / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
  refine Complex.cos_ne_zero_of_arctan_bounds ?_ hr.1 hr.2.le
  intro he
  rw [he, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at h
  exact lt_irrefl _ h

lemma cosAnalytic {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => Complex.cos (f w)) z :=
  Complex.analyticAt_cos.comp hf

lemma coeffAnalytic {p : ℂ} (hp : ‖p‖ ≤ 1/8) : AnalyticAt ℂ coeff p := by
  have hs : ‖p‖ < 1/4 := by linarith
  have hr : AnalyticAt ℂ ratio p := by
    unfold ratio
    exact (cosAnalytic (analyticAt_const.mul
      (((analyticAt_id.fun_pow 2).sub analyticAt_id).sub analyticAt_const))).div
      (cosAnalytic (analyticAt_const.mul analyticAt_id)) (den hs)
  apply hr.congr
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hs)] with q hq
  exact (ite_eq_right (avoid hq)).symm

lemma coeffBound : ∃ C : ℝ, 0 < C ∧ ∀ p : ℂ, ‖p‖ ≤ 1/8 → ‖coeff p‖ ≤ C := by
  have hc : ContinuousOn coeff (Metric.closedBall (0 : ℂ) (1/8)) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    exact (coeffAnalytic hp).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun p hp => ?_⟩
  have hle := hC p (by rwa [Metric.mem_closedBall, dist_zero_right])
  linarith [le_abs_self C]

lemma analytic (K : ℕ) (z : ℂ) (hy : 1 ≤ (scale z).re) (hp : ‖shift K z‖ ≤ 1/8) :
    AnalyticAt ℂ (rr K) z := by
  have hslit : scale z ∈ Complex.slitPlane := Or.inl (by linarith)
  have ha : AnalyticAt ℂ scale z := analyticAt_id.div_const
  have h₁ : AnalyticAt ℂ (fun u => scale u ^ (-1/4 : ℂ)) z :=
    ha.cpow analyticAt_const hslit
  have h₂ : AnalyticAt ℂ (shift K) z :=
    (ha.cpow analyticAt_const hslit).sub analyticAt_const
  have h₃ : AnalyticAt ℂ (coeff ∘ shift K) z := (coeffAnalytic hp).comp h₂
  exact (analyticAt_const.mul h₁).mul h₃

lemma bound (K : ℕ) (z : ℂ) (hy : 1 ≤ (scale z).re) :
    ‖rr K z‖ ≤ ‖coeff (shift K z)‖ := by
  have hn : 1 ≤ ‖scale z‖ := hy.trans (Complex.re_le_norm _)
  have hs : ‖scale z ^ (-1/4 : ℂ)‖ ≤ 1 := by
    rw [show (-1/4 : ℂ) = ((-1/4 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  change ‖(-1 : ℂ)^(K-1) * scale z ^ (-1/4 : ℂ) * coeff (shift K z)‖ ≤ _
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hs

end RR17

theorem rr_ofReal_im (K : ℕ) (u : ℝ) (hu : 0 ≤ u) : (rr K (u : ℂ)).im = 0 := by
  let y := u / (2 * Real.pi)
  have hy : 0 ≤ y := by unfold y; positivity
  have he : (u : ℂ) / (2 * (Real.pi : ℂ)) = (y : ℂ) := by unfold y; push_cast; rfl
  have h₁ : (y : ℂ) ^ (1/2 : ℂ) = ((y ^ (1/2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy]
    push_cast
    rfl
  have h₂ : (y : ℂ) ^ (-1/4 : ℂ) = ((y ^ (-1/4 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hy]
    push_cast
    rfl
  apply Complex.conj_eq_iff_im.mp
  simp only [rr, he, h₁, h₂]
  split <;> simp [← Complex.cos_conj, map_ofNat]

theorem F_ofReal_im (G : ℂ → ℂ) (K : ℕ) (x : X K) (u : ℝ) (hu : 0 ≤ u)
    (hθ : (theta G (u : ℂ)).im = 0) : (F G K x (u : ℂ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [F, map_add, Complex.conj_eq_iff_im.mpr (rr_ofReal_im K u hu), map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [map_div₀, map_mul, map_ofNat, ← Complex.cos_conj, map_sub, map_add,
    Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr hθ]

theorem F_analyticAt (G : ℂ → ℂ) (K : ℕ) (x : X K) (z : ℂ)
    (hr : AnalyticAt ℂ (rr K) z) (hθ : AnalyticAt ℂ (theta G) z) :
    AnalyticAt ℂ (F G K x) z := by
  unfold F
  apply hr.add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact (analyticAt_const.mul (RR17.cosAnalytic
    ((hθ.add analyticAt_const).sub (analyticAt_id.mul analyticAt_const)))).div_const

theorem rr_local :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      ∀ a : ℝ, t K - 100 ≤ a → a ≤ t K + K / 4 → ∀ w : ℂ, ‖w‖ ≤ 7 →
        AnalyticAt ℂ (rr K) ((a : ℂ) + w / (h K : ℂ)) ∧
        ‖rr K ((a : ℂ) + w / (h K : ℂ))‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := RR17.coeffBound
  refine ⟨C,hC,?_⟩
  have hn : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : Tendsto h atTop atTop := Real.tendsto_log_atTop.comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop 400),
    hh.eventually (eventually_ge_atTop 1)] with K hK hk
  intro a ha ha' w hw
  obtain ⟨hy,hp⟩ := RR17.small K hK _ (RR17.disk K hK hk a ha ha' w hw)
  exact ⟨RR17.analytic K _ hy hp, (RR17.bound K _ hy).trans (hb _ hp)⟩


/-- Conclusions in the local variable w, with pointwise assumptions on theta. -/
theorem F_local :
    ∀ᶠ K : ℕ in atTop,
      ∀ a : ℝ, t K - 100 ≤ a → a ≤ t K + K / 4 → ∀ w : ℂ, ‖w‖ ≤ 7 →
        ∀ (G : ℂ → ℂ) (x : X K),
        let z := (a : ℂ) + w / (h K : ℂ)
        (AnalyticAt ℂ (theta G) z →
          AnalyticAt ℂ (F G K x) z ∧
          AnalyticAt ℂ (fun v : ℂ => F G K x ((a : ℂ) + v / (h K : ℂ))) w) ∧
        (w.im = 0 → (rr K z).im = 0 ∧ ((theta G z).im = 0 → (F G K x z).im = 0)) := by
  obtain ⟨_, _, hrr⟩ := rr_local
  have hn : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hh : Tendsto h atTop atTop := Real.tendsto_log_atTop.comp hn
  filter_upwards [hrr, hn.eventually (eventually_ge_atTop 400),
    hh.eventually (eventually_ge_atTop 1)] with K hr hK hk
  intro a ha hb w hw G x z
  constructor
  · intro ht
    have hf := F_analyticAt G K x z (hr a ha hb w hw).1 ht
    have hu : AnalyticAt ℂ (fun v : ℂ => (a : ℂ) + v / (h K : ℂ)) w :=
      analyticAt_const.add analyticAt_id.div_const
    exact ⟨hf,hf.comp (f := fun v : ℂ => (a : ℂ) + v / (h K : ℂ)) (x := w) hu⟩
  · intro hwim
    have hz : (z.re : ℂ) = z := by
      have hi : z.im = 0 := by simp [z, hwim]
      simpa [hi] using Complex.re_add_im z
    have hp : 0 ≤ z.re := by
      have hd : ‖z - (t K : ℂ)‖ ≤ (K : ℝ) / 2 := RR17.disk K hK hk a ha hb w hw
      have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
      rw [Complex.sub_re, Complex.ofReal_re, t] at he
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg (K : ℝ))]
    rw [← hz]
    exact ⟨rr_ofReal_im K _ hp, F_ofReal_im G K x _ hp⟩

end V17
end
end Sourcerr

section Sourcesmall
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical ENNReal Real
namespace V17

private lemma js_round_sin (z : ℝ) :
    2 * |z - round z| ≤ |Real.sin (π * z)| := by
  have hp := Real.pi_pos
  have hb : |π * (z - round z)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hp]
    nlinarith [abs_sub_round z]
  have h := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne',
    show π * (z - round z) = π * z - round z * π by ring,
    Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul] at h
  exact h

private lemma js_sin_measure (c r : ℝ) (hr : 0 ≤ r) :
    volume {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ |Real.sin (π * (x + c))| ≤ r} ≤
      ENNReal.ofReal (2*r) := by
  let J (k : ℤ) := Set.Icc ((k:ℝ) - c - r/2) ((k:ℝ) - c + r/2)
  have hj (k : ℤ) : volume (J k) = ENNReal.ofReal r := by
    rw [show J k = _ from rfl, Real.volume_Icc]
    congr 1
    ring
  refine le_trans (measure_mono (t := J (round c) ∪ J (round c + 1)) ?_) ?_
  · intro x hx
    rcases hx with ⟨⟨hx0,hx1⟩, hs⟩
    have lo : round c ≤ round (x+c) := by
      rw [round_eq, round_eq]
      exact Int.floor_mono (by linarith)
    have hi : round (x+c) ≤ round c + 1 := by
      rw [← round_add_one, round_eq, round_eq]
      exact Int.floor_mono (by linarith)
    have mem : x ∈ J (round (x+c)) := by
      have ha := (js_round_sin (x+c)).trans hs
      have hh := abs_le.mp (show |x+c-round (x+c)| ≤ r/2 by linarith)
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    rcases (show round (x+c) = round c ∨ round (x+c) = round c + 1 by omega) with h|h
    · exact Or.inl (h ▸ mem)
    · exact Or.inr (h ▸ mem)
  · apply (measure_union_le _ _).trans
    rw [hj, hj, two_mul, ENNReal.ofReal_add hr hr]

def jsPhase (α : ℝ) (b : ℂ) (x : ℝ) : ℂ :=
  b + (↑(2 * Real.cos (α + 2*π*x)) : ℂ)

private lemma js_phase_pair (α : ℝ) (b : ℂ) (x y s : ℝ)
    (hx : ‖jsPhase α b x‖ ≤ s) (hy : ‖jsPhase α b y‖ ≤ s) (hs : 0 ≤ s) :
    |Real.sin (π * (x + (y + α / π)))| ≤ Real.sqrt s ∨
    |Real.sin (π * (x + -y))| ≤ Real.sqrt s := by
  have h := (norm_sub_le (jsPhase α b x) (jsPhase α b y)).trans (add_le_add hx hy)
  unfold jsPhase at h
  rw [add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← mul_sub, Real.cos_sub_cos, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show (α + 2*π*x + (α + 2*π*y))/2 = π*(x+(y+α/π)) by
      field_simp [Real.pi_ne_zero]; ring,
    show (α + 2*π*x - (α + 2*π*y))/2 = π*(x+ -y) by ring] at h
  by_contra! hn
  have hl := (mul_le_mul_of_nonneg_left hn.2.le (Real.sqrt_nonneg s)).trans_lt
    (mul_lt_mul_of_pos_right hn.1 ((Real.sqrt_nonneg s).trans_lt hn.2))
  nlinarith [Real.mul_self_sqrt hs]

theorem jsPhase_small (α : ℝ) (b : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    (volume.restrict (Set.Icc (0:ℝ) 1)) {x | ‖jsPhase α b x‖ ≤ s} ≤
      ENNReal.ofReal (4 * Real.sqrt s) := by
  rw [Measure.restrict_apply' measurableSet_Icc]
  by_cases h : ∃ y : ℝ, ‖jsPhase α b y‖ ≤ s
  · obtain ⟨y, hy⟩ := h
    let S (c : ℝ) := {x : ℝ | x ∈ Set.Icc (0:ℝ) 1 ∧ |Real.sin (π * (x + c))| ≤ Real.sqrt s}
    refine le_trans (measure_mono (t := S (y+α/π) ∪ S (-y)) ?_) ?_
    · rintro x ⟨hx,hx'⟩
      exact (js_phase_pair α b x y s hx hy hs).imp (And.intro hx') (And.intro hx')
    · refine (measure_union_le _ _).trans ((add_le_add
        (js_sin_measure _ _ (Real.sqrt_nonneg s)) (js_sin_measure _ _ (Real.sqrt_nonneg s))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
  · have he : {x | ‖jsPhase α b x‖ ≤ s} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩
    simp [he]

private lemma js_tail_integral :
    (∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (8 * (t * Real.exp (-(1/2 * t))))) =
      ENNReal.ofReal 32 := by
  have hi : Integrable (fun t : ℝ => t * Real.exp (-(1/2 * t)))
      (volume.restrict (Set.Ioi 0)) := by
    simpa only [Real.rpow_one, neg_mul, IntegrableOn] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := 1/2)
        (by norm_num) (by norm_num) (by norm_num))
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun t => 8 * (t * Real.exp (-(1/2 * t)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change (0:ℝ) ≤ _
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul 8) hnn, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1/2)
    (by norm_num) (by norm_num)
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.Gamma_two] at h
  simp only [Real.rpow_one] at h
  rw [h]
  norm_num [Real.rpow_two]

theorem js_logNeg_sq_of_small {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Y → ℂ) (hf : Measurable f)
    (hsmall : ∀ s : ℝ, 0 ≤ s → ν {x | ‖f x‖ ≤ s} ≤ ENNReal.ofReal (4 * Real.sqrt s)) :
    Integrable (fun x => (max 0 (-Real.log ‖f x‖))^2) ν ∧
      (∫ x, (max 0 (-Real.log ‖f x‖))^2 ∂ν) ≤ 32 := by
  let g := fun x => max 0 (-Real.log ‖f x‖)
  have hgm : Measurable g := measurable_const.max hf.norm.log.neg
  have hgn : 0 ≤ᵐ[ν] g := Eventually.of_forall fun x => le_max_left _ _
  have h2 : 0 ≤ᵐ[ν] (fun x => g x ^ 2) := Eventually.of_forall fun x => sq_nonneg _
  have hInt (x : Y) : (∫ t in (0:ℝ)..g x, 2*t) = (g x)^2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hb : (∫⁻ x, ENNReal.ofReal ((g x)^2) ∂ν) ≤ ENNReal.ofReal 32 := by
    simp_rw [← hInt]
    have hp : ∀ᵐ t ∂volume.restrict (Set.Ioi (0:ℝ)), 0 ≤ 2*t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) (le_of_lt ht)
    rw [lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t => 2*t) ν hgn hgm.aemeasurable
      (fun _ _ => (continuous_const.mul continuous_id).intervalIntegrable _ _) hp,
      ← js_tail_integral]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have sub : {x | t < g x} ⊆ {x | ‖f x‖ ≤ Real.exp (-t)} := by
      intro x hx
      have hlt := (lt_max_iff.mp (show t < max 0 (-Real.log ‖f x‖) from hx)).resolve_left
        (not_lt.mpr ht.le)
      change ‖f x‖ ≤ Real.exp (-t)
      by_cases hz : f x = 0
      · simpa [hz] using (Real.exp_pos (-t)).le
      rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)]
      linarith
    refine le_trans (mul_le_mul_left ((measure_mono sub).trans
      (hsmall _ (Real.exp_pos _).le)) (ENNReal.ofReal (2*t))) ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_half]
    apply ENNReal.ofReal_le_ofReal
    rw [show -t/2 = -(1/2*t) by ring]
    exact le_of_eq (by ring)
  have hm : AEStronglyMeasurable (fun x => g x ^ 2) ν := (hgm.pow_const 2).aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h2).mpr
    (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h2 hm]
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

theorem js_ae_ne_zero_of_small {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Y → ℂ)
    (hsmall : ∀ s : ℝ, 0 ≤ s → ν {x | ‖f x‖ ≤ s} ≤ ENNReal.ofReal (4 * Real.sqrt s)) :
    ∀ᵐ x ∂ν, f x ≠ 0 := by
  rw [ae_iff]
  simpa using hsmall 0 le_rfl

theorem jsPhase_logNeg_sq (α : ℝ) (b : ℂ) :
    Integrable (fun x => (max 0 (-Real.log ‖jsPhase α b x‖))^2)
      (volume.restrict (Set.Icc (0:ℝ) 1)) ∧
    (∫ x in Set.Icc (0:ℝ) 1, (max 0 (-Real.log ‖jsPhase α b x‖))^2) ≤ 32 :=
  js_logNeg_sq_of_small _ _ (by unfold jsPhase; fun_prop) (jsPhase_small α b)

theorem jsPhase_ae_ne_zero (α : ℝ) (b : ℂ) :
    ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), jsPhase α b x ≠ 0 :=
  js_ae_ne_zero_of_small _ _ (jsPhase_small α b)

private abbrev jsU : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

private theorem jsU_prob : IsProbabilityMeasure jsU := by
  constructor
  simp [jsU, Real.volume_Icc]

private lemma js_section {K : ℕ} (i : Fin (K+1))
    (S : Set (Fin (K+1) → ℝ)) (hS : MeasurableSet S) (d : ℝ≥0∞)
    (hb : ∀ z : Fin K → ℝ, jsU {x | i.insertNth (α := fun _ => ℝ) x z ∈ S} ≤ d) :
    (volume.restrict (Set.Icc (0 : Fin (K+1) → ℝ) (fun _ => 1))) S ≤ d := by
  let _ : IsProbabilityMeasure jsU := jsU_prob
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  have hmp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun _ => jsU) i).symm
  change (Measure.pi (fun _ : Fin (K+1) => jsU)) S ≤ d
  rw [← hmp.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply_symm (hmp.measurable hS)]
  refine le_trans (lintegral_mono (g := fun _ => d) ?_) ?_
  · intro z
    exact hb z
  · simp

theorem jsComplex_small (w b : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    (volume.restrict (Set.Icc (0:ℝ) 1))
      {x : ℝ | ‖b + 2 * Complex.cos (w + (↑(2*π*x) : ℂ))‖ ≤ s} ≤
      ENNReal.ofReal (4 * Real.sqrt s) := by
  refine (measure_mono ?_).trans (jsPhase_small w.re (↑(b.re / Real.cosh w.im)) s hs)
  intro x hx
  have h := (Complex.abs_re_le_norm (b + 2 * Complex.cos (w + (↑(2*π*x) : ℂ)))).trans hx
  have hc : 0 < Real.cosh w.im := lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)
  have hre (u : ℂ) : (Complex.cos u).re = Real.cos u.re * Real.cosh u.im := by
    rw [Complex.cos_eq]
    simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.cosh_ofReal_re]
  simp [Complex.mul_re, Complex.mul_im, hre] at h
  change ‖jsPhase _ _ _‖ ≤ _
  unfold jsPhase
  rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  rw [show b.re / Real.cosh w.im + 2 * Real.cos (w.re + 2*π*x) =
    (b.re + 2 * (Real.cos (w.re + 2*π*x) * Real.cosh w.im)) / Real.cosh w.im by
      field_simp, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact h.trans (le_mul_of_one_le_right hs (Real.one_le_cosh _))

private theorem js_mu_prob (K : ℕ) : IsProbabilityMeasure (μ K) := by
  let _ : IsProbabilityMeasure jsU := jsU_prob
  unfold μ
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin (K+1) => jsU))
  infer_instance

private lemma js_one_out (K : ℕ) (ε : ℝ) : 1 ∉ mid K ε := by
  intro hn
  obtain ⟨hm,_⟩ := mem_filter.mp hn
  obtain ⟨hk,hbad⟩ := mem_sdiff.mp hm
  apply hbad
  apply mem_union_left
  refine mem_filter.mpr ⟨hk, ?_⟩
  rw [Nat.cast_one, Real.log_one]
  exact Even.pow_nonneg (by norm_num : Even 10) _

theorem jsF_measurable (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (z : ℂ) :
    Measurable (fun y => F G K (draw K ε y) z) := by
  have hd : Measurable (draw K ε) := by
    apply Measurable.of_eval
    intro i
    unfold draw
    by_cases hi : i.val ∈ mid K ε
    · simp only [ite_eq_left hi]
      apply Measurable.fract
      unfold arg
      fun_prop
    · simp only [ite_eq_right hi]
      fun_prop
  have hf : Continuous (fun x : X K => F G K x z) := by
    unfold F
    fun_prop
  exact hf.measurable.comp hd

private lemma js_slice_F (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (z : ℂ) (hk : 1 ≤ K)
    (v : X K) (q : Fin K → ℝ) :
    ∃ b : ℂ, ∀ x : ℝ, F G K (draw K ε (v,
      (Fin.ofNat (K+1) 1).insertNth (α := fun _ => ℝ) x q)) z =
        b + 2 * Complex.cos (theta G z + (↑(2*π*x) : ℂ)) := by
  let i := Fin.ofNat (K+1) 1
  let Y := fun x : ℝ => i.insertNth (α := fun _ => ℝ) x q
  let a := fun (x : ℝ) (n : ℕ) => draw K ε (v,Y x) (Fin.ofNat (K+1) n)
  have hi : i.val = 1 := Nat.mod_eq_of_lt (by omega)
  have h1 (x : ℝ) : a x 1 = x := by
    change (if i.val ∈ mid K ε then _ else Y x i) = x
    rw [ite_eq_right (by rw [hi]; exact js_one_out K ε)]
    exact Fin.insertNth_apply_same (α := fun _ => ℝ) i x q
  have hrest (x : ℝ) (n : ℕ) (hn : n ∈ (Icc 1 K).erase 1) : a x n = a 0 n := by
    obtain ⟨hn1,hnk⟩ := mem_erase.mp hn
    have hne : Fin.ofNat (K+1) n ≠ i := by
      intro he
      have hev := congrArg Fin.val he
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_Icc.mp hnk).2), hi] at hev
      exact hn1 hev
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hne
    have hy : Y x (Fin.ofNat (K+1) n) = Y 0 (Fin.ofNat (K+1) n) := by
      rw [← hj]
      simp [Y]
    unfold a draw
    simp only [hy]
  let T := fun (x : ℝ) (n : ℕ) => 2 * Complex.cos (theta G z +
    ((2*π*a x n:ℝ):ℂ) - z * (Real.log n:ℂ)) / (Real.sqrt n:ℂ)
  refine ⟨rr K z + ∑ n ∈ (Icc 1 K).erase 1, T 0 n, ?_⟩
  intro x
  change rr K z + ∑ n ∈ Icc 1 K, T x n = _
  rw [← sum_erase_add _ _ (mem_Icc.mpr ⟨le_rfl,hk⟩ : 1 ∈ Icc 1 K), ← add_assoc]
  have he : ∑ n ∈ (Icc 1 K).erase 1, T x n = ∑ n ∈ (Icc 1 K).erase 1, T 0 n :=
    sum_congr rfl fun n hn => by simp only [T, hrest x n hn]
  rw [he]
  simp [T, h1]

theorem jsF_small (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (z : ℂ) (hk : 1 ≤ K)
    (s : ℝ) (hs : 0 ≤ s) :
    law K {y | ‖F G K (draw K ε y) z‖ ≤ s} ≤ ENNReal.ofReal (4 * Real.sqrt s) := by
  let _ : IsProbabilityMeasure (μ K) := js_mu_prob K
  have hS := measurableSet_le (jsF_measurable G K ε z).norm (measurable_const (a := s))
  unfold law
  rw [Measure.prod_apply hS]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal (4 * Real.sqrt s)) ?_) ?_
  · intro v
    apply js_section (Fin.ofNat (K+1) 1) _ (hS.preimage (measurable_const.prodMk measurable_id))
    intro q
    obtain ⟨b,hb⟩ := js_slice_F G K ε z hk v q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, id_eq, hb]
    exact jsComplex_small (theta G z) b s hs
  · simp

theorem jsF_ae_ne_zero (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (z : ℂ) (hk : 1 ≤ K) :
    ∀ᵐ y ∂law K, F G K (draw K ε y) z ≠ 0 :=
  js_ae_ne_zero_of_small _ _ (jsF_small G K ε z hk)

theorem jsF_logNeg_sq (G : ℂ → ℂ) (K : ℕ) (ε : ℝ) (z : ℂ) (hk : 1 ≤ K) :
    Integrable (fun y => (max 0 (-Real.log ‖F G K (draw K ε y) z‖))^2) (law K) ∧
    (∫ y, (max 0 (-Real.log ‖F G K (draw K ε y) z‖))^2 ∂law K) ≤ 32 :=
  js_logNeg_sq_of_small _ _ (jsF_measurable G K ε z) (jsF_small G K ε z hk)
end V17
end
end Sourcesmall

section Sourcesup
noncomputable section
open MeasureTheory Metric
namespace V17

set_option maxHeartbeats 800000 in
theorem disk_sq_le_boundary_average {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {g : ℂ → ℂ} (hg : ∀ z, ‖z‖ ≤ b → AnalyticAt ℂ g z)
    {w : ℂ} (hw : ‖w‖ ≤ a) :
    ‖g w‖ ^ 2 ≤ b / (b - a) * Real.circleAverage (fun z => ‖g z‖ ^ 2) 0 b := by
  have hb := ha.trans_lt hab
  have hd : DifferentiableOn ℂ g (closedBall 0 |b|) := by
    intro z hz
    exact (hg z (by simpa [mem_closedBall, dist_zero_right, abs_of_pos hb] using hz)).differentiableAt.differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun z => (g z) ^ 2) (closedBall 0 |b|) := hd.pow 2
  have hw' : w ∈ ball (0 : ℂ) |b| := by
    simpa [mem_ball, dist_zero_right, abs_of_pos hb] using hw.trans_lt hab
  have hdist : ∀ z ∈ sphere (0 : ℂ) |b|, b - a ≤ ‖z - w‖ := by
    intro z hz
    have hz' : ‖z‖ = b := by simpa [mem_sphere, dist_zero_right, abs_of_pos hb] using hz
    exact le_trans (by rw [hz']; exact sub_le_sub_left hw _) (norm_sub_norm_le z w)
  have hc := hd.continuousOn.mono sphere_subset_closedBall
  have hk : ContinuousOn (fun z : ℂ => (z - 0) / (z - w)) (sphere 0 |b|) := by
    have hn (c : ℂ) : ContinuousOn (fun z : ℂ => z - c) (sphere 0 |b|) :=
      (continuous_id.sub continuous_const).continuousOn
    refine (hn 0).div (hn w) ?_
    intro z hz
    exact norm_pos_iff.mp ((sub_pos.mpr hab).trans_le (hdist z hz))
  let k := fun z : ℂ => ((z - 0) / (z - w)) • (g z ^ 2)
  have hkc : ContinuousOn k (sphere 0 |b|) := hk.smul (hc.pow 2)
  have hr : ContinuousOn (fun z => (b / (b - a)) • (‖g z‖ ^ 2)) (sphere 0 |b|) :=
    (continuousOn_const (c := b / (b - a))).smul (hc.norm.pow 2)
  have hrepr : Real.circleAverage k 0 b = g w ^ 2 :=
    (hd2.diffContOnCl_ball (Set.Subset.refl _)).circleAverage_smul_div hw'
  calc
    ‖g w‖ ^ 2 = ‖Real.circleAverage k 0 b‖ := by rw [hrepr, norm_pow]
    _ ≤ Real.circleAverage (fun z => ‖k z‖) 0 b := Real.norm_circleAverage_le_circleAverage_norm
    _ ≤ Real.circleAverage (fun z => (b / (b - a)) • (‖g z‖ ^ 2)) 0 b := by
      refine Real.circleAverage_mono hkc.norm.circleIntegrable' hr.circleIntegrable' ?_
      intro z hz
      have hz' : ‖z‖ = b := by simpa [mem_sphere, dist_zero_right, abs_of_pos hb] using hz
      dsimp [k]
      rw [norm_mul, norm_div, sub_zero, hz', norm_pow]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hb.le (sub_pos.mpr hab) (hdist z hz)) (sq_nonneg _)
    _ = _ := by rw [Real.circleAverage_fun_smul, smul_eq_mul]

set_option maxHeartbeats 800000 in
theorem boundary_sq_moment {S : Type*} [MeasurableSpace S] (ν : Measure S) [SFinite ν]
    (f : S → ℂ → ℂ) {b C : ℝ} (hb : 0 ≤ b)
    (hm : ∀ z, ‖z‖ = b → Measurable (fun x => f x z))
    (hc : ∀ x z, ‖z‖ = b → ContinuousAt (f x) z)
    (hi : ∀ z, ‖z‖ = b → Integrable (fun x => ‖f x z‖ ^ 2) ν)
    (hC : ∀ z, ‖z‖ = b → (∫ x, ‖f x z‖ ^ 2 ∂ν) ≤ C) :
    let A := fun x => Real.circleAverage (fun z => ‖f x z‖ ^ 2) 0 b
    Measurable A ∧ Integrable A ν ∧ (∫ x, A x ∂ν) ≤ C := by
  let τ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure τ := by unfold τ; infer_instance
  let u : ℝ → S → ℝ := fun t x => ‖f x (circleMap 0 b t)‖ ^ 2
  have hz (t : ℝ) : ‖circleMap 0 b t‖ = b := by simp [abs_of_nonneg hb]
  have hu : StronglyMeasurable (Function.uncurry u) := by
    apply Measurable.stronglyMeasurable
    apply measurable_uncurry_of_continuous_of_measurable
    · intro x
      have ht : Continuous (fun t => f x (circleMap 0 b t)) := by
        rw [continuous_iff_continuousAt]
        intro t
        exact (hc x _ (hz t)).comp (continuous_circleMap 0 b).continuousAt
      exact ht.norm.pow 2
    · exact fun t => (hm _ (hz t)).norm.pow_const 2
  have hnn (t : ℝ) (x : S) : 0 ≤ u t x := sq_nonneg _
  have he (t : ℝ) : (∫ x, u t x ∂ν) ≤ C := hC _ (hz t)
  have he0 (t : ℝ) : 0 ≤ ∫ x, u t x ∂ν := integral_nonneg (hnn t)
  have hei : Integrable (fun t => ∫ x, u t x ∂ν) τ := by
    refine (integrable_const C).mono' hu.integral_prod_right.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (he0 t)]
      exact he t
  have hui : Integrable (Function.uncurry u) (τ.prod ν) := by
    have hut (t : ℝ) : Integrable (u t) ν := hi _ (hz t)
    apply (integrable_prod_iff hu.aestronglyMeasurable).mpr
    change (∀ᵐ t ∂τ, Integrable (u t) ν) ∧ Integrable (fun t => ∫ x, ‖u t x‖ ∂ν) τ
    refine ⟨Filter.Eventually.of_forall hut, ?_⟩
    have hn (t : ℝ) (x : S) : ‖u t x‖ = u t x := Real.norm_of_nonneg (hnn t x)
    simp_rw [hn]
    exact hei
  have hmass : τ.real Set.univ = 2 * Real.pi := by
    simp [τ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  simp only [Real.circleAverage, smul_eq_mul]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change Measurable (fun x => (2 * Real.pi)⁻¹ * ∫ t, u t x ∂τ) ∧
    Integrable (fun x => (2 * Real.pi)⁻¹ * ∫ t, u t x ∂τ) ν ∧
    (∫ x, (2 * Real.pi)⁻¹ * ∫ t, u t x ∂τ ∂ν) ≤ C
  refine ⟨measurable_const.mul hu.integral_prod_left.measurable,
    hui.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hui]
  have hle := integral_mono hei (integrable_const C) he
  rw [integral_const, hmass, smul_eq_mul] at hle
  exact (inv_mul_le_iff₀ Real.two_pi_pos).mpr hle

theorem exists_disk_majorant_of_radius {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SFinite ν] (f : S → ℂ → ℂ) {a b C : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hm : ∀ z, ‖z‖ = b → Measurable (fun x => f x z))
    (hf : ∀ x z, ‖z‖ ≤ b → AnalyticAt ℂ (f x) z)
    (hi : ∀ z, ‖z‖ = b → Integrable (fun x => ‖f x z‖ ^ 2) ν)
    (hC : ∀ z, ‖z‖ = b → (∫ x, ‖f x z‖ ^ 2 ∂ν) ≤ C) :
    ∃ J : S → ℝ, Measurable J ∧ (∀ x, 0 ≤ J x) ∧
      (∀ x w, ‖w‖ ≤ a → ‖f x w‖ ≤ J x) ∧
      Integrable (fun x => J x ^ 2) ν ∧ (∫ x, J x ^ 2 ∂ν) ≤ C * (b / (b - a)) := by
  let A := fun x => Real.circleAverage (fun z => ‖f x z‖ ^ 2) 0 b
  obtain ⟨hAm, hAi, hAC⟩ := boundary_sq_moment ν f (ha.trans hab.le) hm
    (fun x z hz => (hf x z hz.le).continuousAt) hi hC
  have hpos : 0 ≤ b / (b - a) := div_nonneg (ha.trans hab.le) (sub_nonneg.mpr hab.le)
  let J := fun x => Real.sqrt (b / (b - a) * A x)
  have hsq : (fun x => J x ^ 2) = (fun x => b / (b - a) * A x) := by
    funext x
    exact Real.sq_sqrt (mul_nonneg hpos
      (Real.circleAverage_nonneg_of_nonneg fun z _ => sq_nonneg _))
  refine ⟨J, (measurable_const.mul hAm).sqrt, fun _ => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro x w hw
    exact Real.le_sqrt_of_sq_le (disk_sq_le_boundary_average ha hab (hf x) hw)
  · rw [hsq, integral_const_mul, mul_comm C]
    exact ⟨hAi.const_mul _, mul_le_mul_of_nonneg_left hAC hpos⟩

theorem exists_disk_majorant {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [SFinite ν] (f : S → ℂ → ℂ) {C : ℝ}
    (hm : ∀ z, ‖z‖ ≤ 7 → Measurable (fun x => f x z))
    (hf : ∀ x z, ‖z‖ ≤ 7 → AnalyticAt ℂ (f x) z)
    (hi : ∀ z, ‖z‖ ≤ 7 → Integrable (fun x => ‖f x z‖ ^ 2) ν)
    (hC : ∀ z, ‖z‖ ≤ 7 → (∫ x, ‖f x z‖ ^ 2 ∂ν) ≤ C) :
    ∃ J : S → ℝ, Measurable J ∧ (∀ x, 0 ≤ J x) ∧
      (∀ x w, ‖w‖ ≤ 6 → ‖f x w‖ ≤ J x) ∧
      Integrable (fun x => J x ^ 2) ν ∧ (∫ x, J x ^ 2 ∂ν) ≤ C * 10000 := by
  obtain ⟨J, hJm, hJn, hJf, hJi, hJC⟩ :=
    exists_disk_majorant_of_radius ν f (a := 6) (b := 7) (C := C)
      (by norm_num) (by norm_num) (fun z hz => hm z hz.le) hf
      (fun z hz => hi z hz.le) (fun z hz => hC z hz.le)
  refine ⟨J, hJm, hJn, hJf, hJi, hJC.trans (mul_le_mul_of_nonneg_left (by norm_num) ?_)⟩
  exact le_trans (integral_nonneg (fun _ => sq_nonneg _)) (hC 0 (by norm_num))

end V17
end
end Sourcesup

section Sourcecos
noncomputable section
namespace V17

def cosXi (α : ℝ) (k : ℤ) : ℝ := Real.pi / 2 - α + k * Real.pi

private theorem av_wave (α : ℝ) (k : ℤ) :
    ∃ s : ℝ, |s| = 2 ∧ ∀ z : ℂ,
      2 * Complex.cos (z + α) = s * Complex.sin (z - cosXi α k) := by
  have he : cosXi α k + α = Real.pi / 2 + k * Real.pi := by unfold cosXi; ring
  have hc : Real.cos (cosXi α k + α) = 0 := by
    rw [he, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  refine ⟨-2 * Real.sin (cosXi α k + α), ?_, ?_⟩
  · rw [he, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, abs_mul,
        abs_neg_one_zpow]
    norm_num
  · intro z
    rw [show z + (α : ℂ) = z - (cosXi α k : ℂ) + ((cosXi α k + α : ℝ) : ℂ) by
          push_cast; ring, Complex.cos_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc]
    push_cast
    ring

private theorem av_sin_norm (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, ← sq, mul_pow,
    Real.cosh_sq, Real.cos_sq']
  ring

private theorem av_near (x α : ℝ) :
    ∃ k : ℤ, |x - cosXi α k| ≤ Real.pi / 2 := by
  let y := (x + α - Real.pi / 2) / Real.pi
  refine ⟨round y, ?_⟩
  have he : x - cosXi α (round y) = (y - round y) * Real.pi := by
    rw [sub_mul, show y * Real.pi = x + α - Real.pi / 2 from
      div_mul_cancel₀ _ Real.pi_pos.ne']
    unfold cosXi
    ring
  rw [he, abs_mul, abs_of_pos Real.pi_pos]
  linarith [mul_le_mul_of_nonneg_right (abs_sub_round y) Real.pi_pos.le]

private theorem av_norm_bound (w : ℂ) (hw : |w.re| ≤ Real.pi / 2) :
    ‖w‖ ≤ 3 * ‖Complex.sin w‖ := by
  have hr : |Real.sin w.re| ≤ ‖Complex.sin w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs, av_sin_norm]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hi : |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs, av_sin_norm]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [Real.abs_sinh] at hi
  have hpi : (1:ℝ) / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hr' := (mul_le_mul_of_nonneg_right hpi (abs_nonneg w.re)).trans
    ((Real.mul_abs_le_abs_sin hw).trans hr)
  linarith [Complex.norm_le_abs_re_add_abs_im w,
    (Real.self_le_sinh_iff.mpr (abs_nonneg w.im)).trans hi]

theorem cosPerturb_cover {f : ℂ → ℂ} {α δ : ℝ}
    (hd : 0 < δ) (hsmall : δ ≤ 1/100)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 6 → ‖f z - 2 * Complex.cos (z + α)‖ ≤ δ^2)
    {z : ℂ} (hre : |z.re| ≤ Real.pi) (him : |z.im| ≤ 1) (hz : f z = 0) :
    ∃ k : ℤ, |cosXi α k| ≤ Real.pi + δ ∧ ‖z - cosXi α k‖ < δ := by
  obtain ⟨k, hk⟩ := av_near z.re α
  obtain ⟨s, hs, he⟩ := av_wave α k
  have h := ha z (by linarith [Complex.norm_le_abs_re_add_abs_im z, Real.pi_lt_four])
  rw [hz, zero_sub, norm_neg, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs] at h
  have ht := av_norm_bound (z - cosXi α k) (by simpa using hk)
  have hn : ‖z - cosXi α k‖ < δ := by nlinarith
  refine ⟨k, ?_, hn⟩
  have hl := Complex.abs_re_le_norm (z - cosXi α k)
  rw [Complex.sub_re, Complex.ofReal_re] at hl
  have ht'' := abs_sub (z.re) (z.re - cosXi α k)
  rw [sub_sub_cancel] at ht''
  linarith


private theorem av_sin_error (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 2 := by
  have h := norm_sub_le (Complex.sin w - (w - w ^ 3 / 6)) (w ^ 3 / 6)
  rw [show Complex.sin w - (w - w ^ 3 / 6) - w ^ 3 / 6 = Complex.sin w - w by ring,
    norm_div, norm_pow] at h
  norm_num at h
  have hp : ‖w‖ ^ 5 ≤ ‖w‖ ^ 2 :=
    pow_le_pow_of_le_one (norm_nonneg w) hw (by decide)
  have hq : ‖w‖ ^ 3 ≤ ‖w‖ ^ 2 :=
    pow_le_pow_of_le_one (norm_nonneg w) hw (by decide)
  linarith [Complex.sin_bound hw, sq_nonneg ‖w‖]

private theorem av_inside {δ c : ℝ} (hsmall : δ ≤ 1/100)
    (hc : |c| ≤ Real.pi + δ) {z : ℂ} (hz : ‖z - c‖ ≤ 2 * δ) : ‖z‖ ≤ 6 := by
  have h := norm_add_le (z - (c : ℂ)) (c : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [Real.pi_lt_four]

private theorem av_affine {f : ℂ → ℂ} {α δ : ℝ}
    (hsmall : δ ≤ 1/100)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 6 → ‖f z - 2 * Complex.cos (z + α)‖ ≤ δ^2)
    (k : ℤ) (hk : |cosXi α k| ≤ Real.pi + δ) :
    ∃ s : ℝ, |s| = 2 ∧ ∀ z : ℂ, ‖z - cosXi α k‖ ≤ 2 * δ →
      ‖f z - s * (z - cosXi α k)‖ ≤ 9 * δ ^ 2 := by
  obtain ⟨s, hs, he⟩ := av_wave α k
  refine ⟨s, hs, fun z hz => ?_⟩
  have h := ha z (av_inside hsmall hk hz)
  rw [he] at h
  let w : ℂ := z - cosXi α k
  change ‖w‖ ≤ 2 * δ at hz
  have he' := (av_sin_error w (by linarith)).trans (pow_le_pow_left₀ (norm_nonneg w) hz 2)
  have ht := norm_add_le (f z - (s : ℂ) * Complex.sin w)
    ((s : ℂ) * (Complex.sin w - w))
  rw [show f z - (s : ℂ) * Complex.sin w + s * (Complex.sin w - w) =
        f z - s * w by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, hs] at ht
  change ‖f z - (s : ℂ) * Complex.sin w‖ ≤ δ ^ 2 at h
  change ‖f z - (s : ℂ) * w‖ ≤ _
  linarith

private theorem av_ball {δ c : ℝ} (hd : 0 < δ) (hsmall : δ ≤ 1/100)
    (hc : |c| ≤ Real.pi + δ) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ 6 → DifferentiableAt ℂ f z)
    {s : ℝ} (hs : |s| = 2)
    (ha : ∀ z : ℂ, ‖z - c‖ ≤ 2 * δ → ‖f z - s * (z - c)‖ ≤ 9 * δ ^ 2) :
    (∀ z : ℂ, ‖z - c‖ ≤ δ → deriv f z ≠ 0) ∧
    Set.InjOn f (Metric.closedBall (c : ℂ) δ) := by
  let g : ℂ → ℂ := fun z => f z - s * (z - c)
  have dg : ∀ z : ℂ, ‖z - c‖ ≤ 2 * δ → HasDerivAt g (deriv f z - s) z := by
    intro z hz
    have hlin : HasDerivAt (fun w : ℂ => (s : ℂ) * (w - c)) (s : ℂ) z := by
      simpa using (((hasDerivAt_id' z).sub_const (c : ℂ)).const_mul (s : ℂ))
    exact (hf z (av_inside hsmall hc hz)).hasDerivAt.sub hlin
  have hb : ∀ z : ℂ, ‖z - c‖ ≤ δ → ‖deriv g z‖ ≤ 1 := by
    intro z hz
    have hsub : ∀ w ∈ Metric.closedBall z δ, ‖w - (c : ℂ)‖ ≤ 2 * δ := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have ht := norm_add_le (w - z) (z - (c : ℂ))
      rw [sub_add_sub_cancel] at ht
      linarith
    have hg : DifferentiableOn ℂ g (Metric.closedBall z δ) := fun w hw =>
      (dg w (hsub w hw)).differentiableAt.differentiableWithinAt
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd
      (hg.diffContOnCl_ball (Set.Subset.refl _))
      (fun w hw => ha w (hsub w (Metric.sphere_subset_closedBall hw)))).trans ?_
    rw [div_le_iff₀ hd]
    nlinarith
  have hs' : ‖(s : ℂ)‖ = 2 := by rw [Complex.norm_real, Real.norm_eq_abs, hs]
  constructor
  · intro z hz he
    have h := hb z hz
    rw [(dg z (by linarith)).deriv, he, zero_sub, norm_neg, hs'] at h
    norm_num at h
  · intro x hx y hy hxy
    have hg : ∀ z ∈ Metric.closedBall (c : ℂ) δ, DifferentiableAt ℂ g z := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact (dg z (by linarith)).differentiableAt
    have h := (convex_closedBall (c : ℂ) δ).norm_image_sub_le_of_norm_deriv_le hg
      (fun z hz => hb z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)) hx hy
    have he : g y - g x = (s : ℂ) * (x - y) := by unfold g; rw [hxy]; ring
    rw [he, norm_mul, hs', norm_sub_rev y x] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)] : ‖x - y‖ = 0))

private theorem av_real {δ c : ℝ} (hd : 0 < δ) (hsmall : δ ≤ 1/100)
    (hc : |c| ≤ Real.pi + δ) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ 6 → DifferentiableAt ℂ f z)
    (hr : ∀ x : ℝ, |x| ≤ 6 → (f x).im = 0)
    {s : ℝ} (hs : |s| = 2)
    (ha : ∀ z : ℂ, ‖z - c‖ ≤ 2 * δ → ‖f z - s * (z - c)‖ ≤ 9 * δ ^ 2) :
    ∃ x : ℝ, |x - c| < δ ∧ f x = 0 := by
  let g : ℝ → ℝ := fun x => (f x).re
  have hab : c - δ ≤ c + δ := by linarith
  have hb : ∀ x ∈ Set.Icc (c - δ) (c + δ), ‖(x : ℂ) - c‖ ≤ 2 * δ := by
    intro x hx
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hg : ContinuousOn g (Set.Icc (c - δ) (c + δ)) := by
    intro x hx
    have h := (hf x (av_inside hsmall hc (hb x hx))).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (h.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hp : ∀ x ∈ Set.Icc (c - δ) (c + δ), |g x - s * (x - c)| ≤ 9 * δ ^ 2 := by
    intro x hx
    have h := (Complex.abs_re_le_norm _).trans (ha x (hb x hx))
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re] at h
    exact h
  have hl := abs_le.mp (hp _ (Set.left_mem_Icc.mpr hab))
  have hu := abs_le.mp (hp _ (Set.right_mem_Icc.mpr hab))
  have hlt : 9 * δ ^ 2 < 2 * δ := by nlinarith
  have hm : (0 : ℝ) ∈ g '' Set.Ioo (c - δ) (c + δ) := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at hs
      rw [hs] at hl hu
      exact intermediate_value_Ioo hab hg ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos h] at hs
      rw [show s = -2 by linarith] at hl hu
      exact intermediate_value_Ioo' hab hg ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hzero⟩ := hm
  have hnorm := av_inside hsmall hc (hb x ⟨hx.1.le, hx.2.le⟩)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  refine ⟨x, abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
  exact Complex.ext hzero (hr x hnorm)

theorem cosPerturb_one {f : ℂ → ℂ} {α δ : ℝ}
    (hd : 0 < δ) (hsmall : δ ≤ 1/100)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 6 → DifferentiableAt ℂ f z)
    (hr : ∀ x : ℝ, |x| ≤ 6 → (f x).im = 0)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 6 → ‖f z - 2 * Complex.cos (z + α)‖ ≤ δ^2)
    (k : ℤ) (hk : |cosXi α k| ≤ Real.pi + δ) :
    ∃ x : ℝ, |x - cosXi α k| < δ ∧ f x = 0 ∧ deriv f x ≠ 0 ∧
      ∀ z : ℂ, ‖z - cosXi α k‖ ≤ δ → f z = 0 → z = x := by
  obtain ⟨s, hs, hlin⟩ := av_affine hsmall ha k hk
  obtain ⟨x, hx, hz⟩ := av_real hd hsmall hk hf hr hs hlin
  obtain ⟨hdv, hinj⟩ := av_ball hd hsmall hk hf hs hlin
  have hx' : ‖(x : ℂ) - cosXi α k‖ ≤ δ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hx.le
  refine ⟨x, hx, hz, hdv x hx', fun z hnear hzero => ?_⟩
  exact hinj (by rwa [Metric.mem_closedBall, dist_eq_norm])
    (by rwa [Metric.mem_closedBall, dist_eq_norm]) (hzero.trans hz.symm)


theorem cosPerturb_root {f : ℂ → ℂ} {α δ : ℝ}
    (hd : 0 < δ) (hsmall : δ ≤ 1/100)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 6 → DifferentiableAt ℂ f z)
    (hr : ∀ x : ℝ, |x| ≤ 6 → (f x).im = 0)
    (ha : ∀ z : ℂ, ‖z‖ ≤ 6 → ‖f z - 2 * Complex.cos (z + α)‖ ≤ δ^2)
    {z : ℂ} (hre : |z.re| ≤ Real.pi) (him : |z.im| ≤ 1) (hz : f z = 0) :
    z.im = 0 ∧ deriv f z ≠ 0 ∧
      ∃ k : ℤ, |cosXi α k| ≤ Real.pi + δ ∧ |z.re - cosXi α k| < δ := by
  obtain ⟨k, hk, hnear⟩ := cosPerturb_cover hd hsmall ha hre him hz
  obtain ⟨x, hx, _, hderiv, hu⟩ := cosPerturb_one hd hsmall hf hr ha k hk
  rw [hu z hnear.le hz]
  exact ⟨Complex.ofReal_im x, hderiv, k, hk, hx⟩

end V17
end
end Sourcecos
