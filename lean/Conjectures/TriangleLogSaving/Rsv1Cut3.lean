import Mathlib

open Complex Filter Topology
open scoped Classical
noncomputable section
namespace RSWindow

def N (p : ℂ) := cos (2 * (Real.pi : ℂ) * (p^2 - p - 1/16))
def D (p : ℂ) := cos (2 * (Real.pi : ℂ) * p)
def C (p : ℂ) := if p = 1/4 ∨ p = 3/4 then (1/2 : ℂ) else N p / D p
lemma an (x : ℂ) : AnalyticAt ℂ N x := by
  unfold N
  exact analyticAt_cos.comp (f := fun p : ℂ => 2 * (Real.pi : ℂ) * (p^2-p-1/16)) (by fun_prop)
lemma ad (x : ℂ) : AnalyticAt ℂ D x := by
  unfold D
  exact analyticAt_cos.comp (f := fun p : ℂ => 2 * (Real.pi : ℂ) * p) (by fun_prop)

lemma special (x : ℂ) (h : x = 1/4 ∨ x = 3/4) :
    N x = 0 ∧ D x = 0 ∧ deriv D x ≠ 0 ∧ deriv N x / deriv D x = 1/2 := by
  have hn : HasDerivAt N (-sin (2*(Real.pi : ℂ)*(x^2-x-1/16)) * (2*(Real.pi : ℂ)*(2*x-1))) x := by
    unfold N
    convert (((((hasDerivAt_id' x).pow 2).sub (hasDerivAt_id' x)).sub_const (1/16)).const_mul
      (2*(Real.pi : ℂ))).ccos using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  have hd : HasDerivAt D (-sin (2*(Real.pi : ℂ)*x) * (2*(Real.pi : ℂ))) x := by
    unfold D
    simpa using ((hasDerivAt_id' x).const_mul (2*(Real.pi : ℂ))).ccos
  rw [hn.deriv, hd.deriv]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold N D
  rcases h with rfl | rfl
  · rw [show 2*(Real.pi : ℂ)*((1/4)^2-1/4-1/16) = -((Real.pi : ℂ)/2) by ring,
        show 2*(Real.pi : ℂ)*(1/4) = (Real.pi : ℂ)/2 by ring]
    simp [cos_pi_div_two, sin_pi_div_two, hp]
    field_simp
    ring
  · rw [show 2*(Real.pi : ℂ)*((3/4)^2-3/4-1/16) = -((Real.pi : ℂ)/2) by ring,
        show 2*(Real.pi : ℂ)*(3/4) = (Real.pi : ℂ)/2 + (Real.pi : ℂ) by ring]
    simp [cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two, hp]
    field_simp
    ring

lemma prodC (x : ℂ) (h : D x = 0 → x = 1/4 ∨ x = 3/4) :
    AnalyticAt ℂ C x ∧ C x * D x = N x := by
  by_cases e : D x = 0
  · obtain ⟨u,v,w,q⟩ := special x (h e)
    refine ⟨?_, by rw [e, mul_zero, u]⟩
    have b : dslope D x x ≠ 0 := by rwa [dslope_same]
    apply (((an x).dslope x).div ((ad x).dslope x) b).congr
    filter_upwards [(((ad x).dslope x).continuousAt.eventually_ne b)] with y hy
    change dslope N x y / dslope D x y = C y
    by_cases r : y = x
    · subst y
      rw [dslope_same, dslope_same, q, C, ite_eq_left (h e)]
    rw [dslope_of_ne _ r, slope_def_field, v, sub_zero] at hy
    have m : ¬ (y = 1/4 ∨ y = 3/4) := fun s => hy (by rw [(special y s).2.1, zero_div])
    rw [C, ite_eq_right m, dslope_of_ne _ r, dslope_of_ne _ r, slope_def_field,
      slope_def_field, u, v, sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr r)]
  · refine ⟨?_, by rw [C, ite_eq_right (fun s => e (special x s).2.1), div_mul_cancel₀ _ e]⟩
    apply ((an x).div (ad x) e).congr
    filter_upwards [(ad x).continuousAt.eventually_ne e] with y hy
    exact (ite_eq_right (fun s => hy (special y s).2.1) : C y = _).symm

def Y (z : ℂ) := z / (2 * (Real.pi : ℂ))
def P (k : ℕ) (z : ℂ) := Y z ^ (1/2 : ℂ) - k
lemma yr (z : ℂ) : (Y z).re = z.re / (2 * Real.pi) := by
  rw [Y, show 2*(Real.pi : ℂ) = ((2*Real.pi : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]

lemma locate (k : ℕ) (z : ℂ) (lo : 2*Real.pi*k^2 < z.re)
    (hi : z.re < 2*Real.pi*((k : ℝ)+1)^2) (h : D (P k z) = 0) :
    P k z = 1/4 ∨ P k z = 3/4 := by
  obtain ⟨m,hm⟩ := cos_eq_zero_iff.mp h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : P k z = (2*(m : ℂ)+1)/4 := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hp)
    rw [hm]; ring
  let r : ℝ := (2*(m : ℝ)+1)/4 + k
  have eq : Y z ^ (1/2 : ℂ) = (r : ℂ) := by
    unfold P at e
    rw [sub_eq_iff_eq_add.mp e]
    unfold r
    push_cast
    rfl
  have ey : Y z = ((r^2 : ℝ) : ℂ) := by
    rw [ofReal_pow, ← eq, one_div, cpow_ofNat_inv_pow]
  have hr : 0 ≤ r := by
    rw [ey, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (sq_nonneg r), ofReal_inj] at eq
    exact (Real.rpow_nonneg (sq_nonneg r) (1/2)).trans eq.le
  have b := yr z
  rw [ey, ofReal_re] at b
  have hp' : 0 < 2*Real.pi := by positivity
  have a1 : (k : ℝ)^2 < r^2 := by rw [b]; exact (lt_div_iff₀ hp').mpr (by linarith)
  have a2 : r^2 < ((k : ℝ)+1)^2 := by rw [b]; exact (div_lt_iff₀ hp').mpr (by linarith)
  have a3 : (k : ℝ) < r := by nlinarith
  have a4 : r < (k : ℝ)+1 := by nlinarith
  unfold r at a3 a4
  have m1 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
  have m2 : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
  rw [e]
  interval_cases m <;> norm_num

def U := {z : ℂ | 0 < z.re} ∩ ({z : ℂ | -(1/2) < z.im} ∩ {z : ℂ | z.im < 1/2})
def Q (z : ℂ) := Y z ^ (1/4 : ℂ)
def H (k : ℕ) (S : ℂ → ℂ) (z : ℂ) :=
  (-1 : ℂ)^(k-1) * N (P k z) + Q z * D (P k z) * S z
lemma slit {z : ℂ} (h : 0 < z.re) : Y z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl (by rw [yr]; positivity))
lemma ay (z : ℂ) : AnalyticAt ℂ Y z := by unfold Y; fun_prop
lemma ap (k : ℕ) {z : ℂ} (h : 0 < z.re) : AnalyticAt ℂ (P k) z :=
  ((ay z).cpow analyticAt_const (slit h)).sub analyticAt_const

lemma nonzeroH (k : ℕ) (S : ℂ → ℂ) : H k S 0 ≠ 0 := by
  have hn : N (-(k : ℂ)) ≠ 0 := by
    unfold N
    rw [show 2*(Real.pi : ℂ)*((-(k : ℂ))^2 - -(k : ℂ) - 1/16) =
      (((k^2+k : ℕ) : ℂ) * (2*(Real.pi : ℂ)) - (Real.pi : ℂ)/8) by push_cast; ring, cos_nat_mul_two_pi_sub]
    have b := Real.cos_pos_of_mem_Ioo (x := Real.pi/8)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact_mod_cast b.ne'
  simp [H, P, Q, Y, hn]

lemma isolated (k : ℕ) (S : ℂ → ℂ) (s : ∀ z : ℂ, |z.im| < 1/2 → AnalyticAt ℂ S z)
    {x : ℂ} (hx : x ∈ U) : ¬ ∃ᶠ z in 𝓝[≠] x, H k S z = 0 := by
  have a : AnalyticOnNhd ℂ (H k S) U := by
    intro z hz
    have b := ap k hz.1
    have q : AnalyticAt ℂ Q z := (ay z).cpow analyticAt_const (slit hz.1)
    exact (analyticAt_const.mul ((an _).comp b)).add
      ((q.mul ((ad _).comp b)).mul (s z (abs_lt.mpr hz.2)))
  have c : Convex ℝ U := (convex_halfSpace_re_gt _).inter
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  intro he
  have eq := a.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const c.isPreconnected hx he
  have cy (r : ℂ) (hr : 0 < r.re) : ContinuousAt (fun z => Y z ^ r) 0 :=
    (continuousAt_cpow_const_of_re_pos (z := Y 0) (.inl (by simp [Y])) hr).comp
      (ay 0).continuousAt
  have p : ContinuousAt (P k) 0 := (cy _ (by norm_num)).sub continuousAt_const
  have q : ContinuousAt Q 0 := cy _ (by norm_num)
  have ch : ContinuousAt (H k S) 0 :=
    (continuousAt_const.mul ((an _).continuousAt.comp p)).add
      ((q.mul ((ad _).continuousAt.comp p)).mul (s 0 (by norm_num)).continuousAt)
  have t : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt (x := 0)).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto
  obtain ⟨r,hr,hn⟩ := ((eventually_mem_nhdsWithin).and
    (t.eventually (ch.eventually_ne (nonzeroH k S)))).exists
  exact hn (eq (show (r : ℂ) ∈ U from ⟨hr, by simp, by simp⟩))

def W (k : ℕ) (S : ℂ → ℂ) (z : ℂ) :=
  (-1 : ℂ)^(k-1) * Y z ^ (-1/4 : ℂ) * C (P k z) + S z

lemma localW (k : ℕ) (S : ℂ → ℂ) (z : ℂ) (s : AnalyticAt ℂ S z)
    (lo : 2*Real.pi*k^2 < z.re) (hi : z.re < 2*Real.pi*((k : ℝ)+1)^2) :
    AnalyticAt ℂ (W k S) z ∧ (W k S z = 0 → H k S z = 0) := by
  have hz : 0 < z.re := lt_of_le_of_lt (by positivity) lo
  obtain ⟨ac,ec⟩ := prodC _ (locate k z lo hi)
  refine ⟨((analyticAt_const.mul ((ay z).cpow analyticAt_const (slit hz))).mul
    (ac.comp (ap k hz))).add s, ?_⟩
  intro h
  have nq : Q z ≠ 0 := cpow_ne_zero_iff.mpr (.inl (slitPlane_ne_zero (slit hz)))
  have ew : Y z ^ (-1/4 : ℂ) = (Q z)⁻¹ := by rw [neg_div, cpow_neg]; rfl
  unfold W at h
  rw [ew] at h
  unfold H
  rw [← ec, ← neg_eq_iff_add_eq_zero.mpr h]
  field_simp
  ring

end RSWindow
open RSWindow
set_option maxHeartbeats 1600000 in
theorem Conjectures.TriangleLogSaving.Rsv1Cut3 : (open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1 / 4) = (Real.log ‖Complex.Gamma (1 / 4)‖ : ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w
let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1 / 4 + Complex.I * z / 2) - G (1 / 4 - Complex.I * z / 2)) / (2 * Complex.I)
    - z * (Real.log Real.pi : ℂ) / 2
let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z / (2 * (Real.pi : ℂ))
  let p := y ^ (1 / 2 : ℂ) - (K : ℂ)
  let C₀ := if p = 1 / 4 ∨ p = 3 / 4 then (1 / 2 : ℂ) else
    Complex.cos (2 * (Real.pi : ℂ) * (p ^ 2 - p - 1 / 16)) /
      Complex.cos (2 * (Real.pi : ℂ) * p)
  (-1 : ℂ) ^ (K - 1) * y ^ (-1 / 4 : ℂ) * C₀
∀ (G : ℂ → ℂ), IsLogGamma G →
∀ (K : ℕ) (t L : ℝ), 1 ≤ K → 4 < L →
  let ell := 2 * Real.sqrt t
  2 * Real.pi * (K : ℝ) ^ 2 ≤ t →
  t + ell < 2 * Real.pi * ((K : ℝ) + 1) ^ 2 →
  ∀ (a : ℕ → ℝ),
    let F := fun (z : ℂ) => Rr K z +
      ∑ n ∈ Finset.Icc 1 K,
        2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
          (Real.sqrt n : ℂ)
    let roots := {z : ℂ | t < z.re ∧ z.re < t + ell ∧ |L * z.im| ≤ 2 ∧ F z = 0}
    roots.Finite ∧
    ∀ z ∈ roots, AnalyticAt ℂ F z ∧ 0 < analyticOrderNatAt F z) := by
  intro IsLogGamma th Rr G hG K t L hk hL ell ht hu a F roots
  have ath (z : ℂ) (hz : |z.im| < 1/2) : AnalyticAt ℂ (th G) z := by
    let V := {w : ℂ | 0 < w.re}
    have ho : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have d : DifferentiableOn ℂ G V :=
      fun w hw => (hG.2 w hw).1.differentiableWithinAt
    have hp : 1/4 + I*z/2 ∈ V := by
      norm_num [V, div_ofNat_re, mul_re]
      linarith [(abs_lt.mp hz).2]
    have hm : 1/4 - I*z/2 ∈ V := by
      norm_num [V, div_ofNat_re, mul_re]
      linarith [(abs_lt.mp hz).1]
    have bp := (d.analyticAt (ho.mem_nhds hp)).comp (f := fun y : ℂ => 1/4 + I*y/2) (x := z)
      (show AnalyticAt ℂ (fun y : ℂ => 1/4 + I*y/2) z by fun_prop)
    have bm := (d.analyticAt (ho.mem_nhds hm)).comp (f := fun y : ℂ => 1/4 - I*y/2) (x := z)
      (show AnalyticAt ℂ (fun y : ℂ => 1/4 - I*y/2) z by fun_prop)
    exact (bp.sub bm)|>.div_const (c := 2 * I) |>.sub
      (show AnalyticAt ℂ (fun y : ℂ => y * (Real.log Real.pi : ℂ) / 2) z by fun_prop)
  let S := fun z : ℂ => ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)
  have s (z : ℂ) (hz : |z.im| < 1/2) : AnalyticAt ℂ S z := by
    let f := fun (n : ℕ) (y : ℂ) =>
      2 * Complex.cos (th G y + (a n : ℂ) - y * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)
    have b (n : ℕ) (_ : n ∈ Finset.Icc 1 K) : AnalyticAt ℂ (f n) z := by
      have c : AnalyticAt ℂ (fun y => th G y + (a n : ℂ) - y * (Real.log n : ℂ)) z :=
        ((ath z hz).add analyticAt_const).sub (by fun_prop)
      exact (analyticAt_const.mul (analyticAt_cos.comp c)).div_const
    have e : S = ∑ n ∈ Finset.Icc 1 K, f n := by ext y; simp [S, f, Finset.sum_apply]
    rw [e]
    exact Finset.analyticAt_sum (Finset.Icc 1 K) b
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have bound (z : ℂ) (hz : |L*z.im| ≤ 2) : |z.im| < 1/2 := by
    rw [abs_mul, abs_of_pos (show 0 < L by linarith)] at hz
    nlinarith
  let B := {z : ℂ | t ≤ z.re ∧ |L*z.im| ≤ 2}
  have bu (z : ℂ) (h : z ∈ B) : z ∈ U := ⟨tp.trans_le h.1, abs_lt.mp (bound z h.2)⟩
  have info (z : ℂ) (hz : z ∈ roots) : AnalyticAt ℂ F z ∧ H K S z = 0 := by
    have w := localW K S z (s z (bound z hz.2.2.1)) (ht.trans_lt hz.1) (hz.2.1.trans hu)
    exact ⟨w.1, w.2 hz.2.2.2⟩
  constructor
  · by_contra hi
    have sub : roots ⊆ Metric.closedBall (0 : ℂ) (t + ell + 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (norm_le_abs_re_add_abs_im z).trans
      rw [abs_of_pos (tp.trans hz.1)]
      linarith [hz.2.1, bound z hz.2.2.1]
    obtain ⟨x, _, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi
      (isCompact_closedBall _ _) sub
    have cb : IsClosed B := (isClosed_le continuous_const continuous_re).inter
      (isClosed_le (continuous_const.mul continuous_im).abs continuous_const)
    have xb : x ∈ B := cb.mem_of_frequently_of_tendsto
      ((accPt_iff_frequently.mp hx).mono (fun z h => show z ∈ B from
        ⟨h.2.1.le, h.2.2.2.1⟩)) tendsto_id
    exact isolated K S s (bu x xb) ((accPt_iff_frequently_nhdsNE.mp hx).mono
      (fun z hz => (info z hz).2))
  · intro z hz
    have az := (info z hz).1
    refine ⟨az, Nat.pos_of_ne_zero ?_⟩
    have nt : analyticOrderAt F z ≠ ⊤ := by
      intro h
      apply isolated K S s (bu z ⟨hz.1.le, hz.2.2.1⟩)
      have op : IsOpen {y : ℂ | t < y.re ∧ y.re < t + ell ∧ |y.im| < 1/2} :=
        (isOpen_lt continuous_const continuous_re).inter
          ((isOpen_lt continuous_re continuous_const).inter
            (isOpen_lt continuous_im.abs continuous_const))
      have ev := op.mem_nhds (x := z) ⟨hz.1, hz.2.1, bound z hz.2.2.1⟩
      apply Eventually.frequently
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [ev, analyticOrderAt_eq_top.mp h] with y hy ey
      exact (localW K S y (s y hy.2.2) (ht.trans_lt hy.1) (hy.2.1.trans hu)).2 ey
    intro hn
    have e := Nat.cast_analyticOrderNatAt nt
    rw [hn, Nat.cast_zero] at e
    exact (analyticOrderAt_eq_zero.mp e.symm).elim (fun h => h az) (fun h => h hz.2.2.2)
