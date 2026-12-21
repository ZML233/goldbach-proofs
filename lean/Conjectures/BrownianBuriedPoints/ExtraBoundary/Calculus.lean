import Conjectures.BrownianBuriedPoints.Reunion.MeanGain

-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0

Producing the pair of analytic coordinates from the marked disk. The
outside branch of the square root agrees near the uppermost point,
then the identity theorem propagates the formula around the circle.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
namespace Window
structure CenteredMark (W : Window) (A : Atlas) : Prop where
  full : BoundedHol A.full 1 W.R (1/W.a)
  cap : ball (1:ℂ) (2*W.r) ∩ disk ⊆ A.U
  tip : A.full 1 = 1
  pole : ‖A.out 0‖ ≤ 1/2

namespace CenteredMark
variable {W : Window} {A : Atlas} (h : W.CenteredMark A)
include h

lemma zero : A.chart 0 = 1 :=
  A.chart_zero W.rpos h.cap h.tip
    (h.full.diff.differentiableAt (ball_mem_nhds _ W.Rpos)).continuousAt

lemma bound : BoundedHol A.chart 0 W.r 2 := A.chart_bound W.rpos W.rlt h.cap h.pole

lemma low {v : ℂ} (hv : v ∈ ball 0 (2*W.T)) : W.m ≤ ‖dslope A.chart 0 v‖ := by
  rw [mem_ball,dist_zero_right] at hv
  have h1 := A.chart_lower W.rpos W.rlt h.cap W.Rpos (one_div_pos.mpr W.apos) h.full h.tip
  have h2 := (h.bound.slope W.rpos).change W.rpos
    (show v ∈ ball (0:ℂ) W.r by rw [mem_ball,dist_zero_right]; linarith [W.Tsmall,W.rpos])
  rw [dslope_same,sub_zero,norm_sub_rev] at h2
  have h3 := (norm_sub_norm_le (deriv A.chart 0) (dslope A.chart 0 v)).trans h2
  have hr := W.rpos
  have h4 := mul_le_mul_of_nonneg_left hv.le (by positivity : 0 ≤ 2*(2*2/W.r)/W.r)
  have h5 : W.m+(2*(2*2/W.r)/W.r)*(2*W.T) ≤ W.R/(2*(1/W.a)) := W.mlt
  linarith

lemma hull (s : Height) (hd : W.Small s.d) :
    ∃ H : Hull (W.C*s.d), H.U = A.cutDomain s :=
  A.inner_hull W.rpos W.rlt h.cap h.pole h.zero s hd.lt

lemma qholo (s : Height) (hd : W.Small s.d) {H : Hull (W.C*s.d)}
    (he : H.U = A.cutDomain s) :
    DifferentiableOn ℂ (A.after H he).chart (ball 0 (2*W.T)) :=
  (A.after_diff W.rpos W.rlt h.cap h.pole hd.lt H he).mono (ball_subset_ball W.Tsmall.le)

lemma cross_real (s : Height) (hd : W.Small s.d) {H : Hull (W.C*s.d)}
    (he : H.U = A.cutDomain s) {v : ℂ} (hv : v ∈ upper) (hv' : ‖v‖ < 2*W.T)
    (hb : bend s.d v ∈ upper) :
    (A.after H he).chart v = H.reflected (A.chart (bend s.d v)) := by
  have h1 : ‖s.push v‖ < W.r := by linarith [s.push_norm v,hd.lt,W.Tsmall,W.rpos]
  have hm := upper_cap W.rpos h.cap (s.push_off hv).1 h1
  have hc : s.slit.out (cay v) = cay (s.push v) := by
    change cay (s.push (port (cay v))) = _
    rw [port_cay (cay_ne hv.le)]
  have hu : cay v ∈ (A.after H he).U :=
    ⟨cay_maps hv,show s.slit.out (cay v) ∈ A.U by rwa [hc]⟩
  have hw : A.inn (cay (s.push v)) ∈ H.U := by
    rw [he]
    refine ⟨A.inTo hm,show A.out (A.inn (cay (s.push v))) ∈ s.slit.U from ?_⟩
    rw [A.right _ hm,← hc]
    exact s.slit.outTo (cay_maps hv)
  rw [← push_bend s hv hb,A.chart_in W.rpos h.cap (s.push_off hv).1 h1,
    H.refl_in hw,Atlas.chart,(A.after H he).refl_in hu]
  change H.inn (A.inn (s.slit.out (cay v))) = _
  rw [hc]

lemma cross (s : Height) (hd : W.Small s.d) {H : Hull (W.C*s.d)}
    (he : H.U = A.cutDomain s) {v : ℂ} (hv : v ∈ sphere 0 W.T) :
    (A.after H he).chart v = H.reflected (A.chart (bend s.d v)) := by
  let S := sphere (0:ℂ) W.T
  have hT := W.Tpos
  have h1 : AnalyticOnNhd ℂ (A.after H he).chart S := fun _ hw =>
    (h.qholo s hd he).analyticAt (isOpen_ball.mem_nhds
      (sphere_subset_ball (by linarith : W.T < 2*W.T) hw))
  have ha {w : ℂ} (hw : w ∈ S) : AnalyticAt ℂ (bend s.d) w := by
    have hn : ‖w‖ = W.T := by simpa only [S,mem_sphere,dist_zero_right] using hw
    exact bend_analytic (norm_pos_iff.mp (hT.trans_eq hn.symm)) (hd.ready w hw).1
  have h2 : AnalyticOnNhd ℂ (H.reflected ∘ A.chart ∘ bend s.d) S := by
    intro w hw
    have hn : ‖w‖ = W.T := by simpa only [S,mem_sphere,dist_zero_right] using hw
    have hb := (hd.ready w hw).2
    have he1 := norm_sub_norm_le (bend s.d w) w
    have he2 := norm_sub_norm_le w (bend s.d w)
    rw [norm_sub_rev] at he2
    have hm : bend s.d w ∈ ball 0 (2*W.T) := by rw [mem_ball,dist_zero_right]; linarith
    have hl := h.low hm
    have h3 : W.C*s.d < ‖A.chart (bend s.d w)-1‖ := by
      rw [← h.zero,← slope_difference_zero,norm_mul]
      exact hd.sep.trans_le (mul_le_mul (by linarith) hl W.mpos.le (norm_nonneg _))
    have h4 : AnalyticAt ℂ A.chart (bend s.d w) :=
      h.bound.diff.analyticAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith [W.Tsmall,W.rpos] : 2*W.T ≤ W.r) hm))
    have h5 : AnalyticAt ℂ H.reflected (A.chart (bend s.d w)) :=
      H.refl_holo.analyticAt (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        |>.mem_nhds h3)
    exact h5.comp (f := A.chart ∘ bend s.d) (h4.comp (ha hw))
  let z := (W.T:ℂ)*I
  have hz : z ∈ S := by
    unfold S; rw [mem_sphere,dist_zero_right,show z = _ * _ from rfl,norm_mul,norm_I,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,mul_one]
  have hr : 1 < Module.rank ℝ ℂ := Module.one_lt_rank_of_one_lt_finrank
    (by norm_num [Complex.finrank_real_complex])
  have h3 : (A.after H he).chart =ᶠ[𝓝 z] H.reflected ∘ A.chart ∘ bend s.d := by
    have hz1 : z ∈ upper := by simpa [z,upper]
    have hz2 : bend s.d z ∈ upper := by
      have hb := (hd.ready z hz).2
      have hx := neg_le_abs (bend s.d z-z).im
      have ht := (abs_im_le_norm (bend s.d z-z)).trans_lt hb
      rw [Complex.sub_im,show z.im = W.T by simp [z]] at hx ht
      change 0 < (bend s.d z).im
      linarith
    have hz3 : ‖z‖ < 2*W.T := by
      have h4 : ‖z‖ = W.T := by simpa only [S,mem_sphere,dist_zero_right] using hz
      linarith
    filter_upwards [upper_open.mem_nhds hz1,continuous_norm.continuousAt.eventually
      (gt_mem_nhds hz3),(ha hz).continuousAt.eventually (upper_open.mem_nhds hz2)]
      with w hw hw' hw'' using h.cross_real s hd he hw hw' hw''
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (isPreconnected_sphere hr 0 W.T) hz h3 hv

def pair (s : Height) (hd : W.Small s.d) {H : Hull (W.C*s.d)}
    (he : H.U = A.cutDomain s) : TwoCharts W.T 2 W.m W.C where
  d := s.d
  pos := s.pos
  A := H
  Z := A.chart
  Q := (A.after H he).chart
  one := h.zero
  zBound := h.bound.mono (ball_subset_ball (by linarith [W.Tsmall,W.rpos]))
  low := fun _ hv => h.low hv
  qDiff := h.qholo s hd he
  eq := fun _ hv => h.cross s hd he hv

end CenteredMark
end Window
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Second-order expansions along a filter, with explicit coefficients. -/
open Filter Set
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι 𝕜 : Type} [NontriviallyNormedField 𝕜]

structure Scale (ι 𝕜 : Type) [NontriviallyNormedField 𝕜] where
  l : Filter ι
  d : ι → 𝕜
  ht : Tendsto d l (𝓝 0)
  hn : ∀ᶠ i in l, d i ≠ 0

def Expansion (s : Scale ι 𝕜) (f : ι → 𝕜) (a b c : 𝕜) : Prop :=
  ∃ u : ι → 𝕜, Tendsto u s.l (𝓝 c) ∧
    ∀ᶠ i in s.l, f i = a + b * s.d i + u i * s.d i ^ 2

namespace Expansion
variable {s : Scale ι 𝕜} {f g : ι → 𝕜} {a b c x y z : 𝕜}

lemma const (s : Scale ι 𝕜) (x : 𝕜) : Expansion s (fun _ => x) x 0 0 :=
  ⟨_,tendsto_const_nhds,Eventually.of_forall fun _ => by ring⟩

lemma step (s : Scale ι 𝕜) : Expansion s s.d 0 1 0 :=
  ⟨_,tendsto_const_nhds,Eventually.of_forall fun _ => by ring⟩

lemma of_limit (h : Tendsto (fun i => (f i-a-b*s.d i)/s.d i^2) s.l (𝓝 c)) :
    Expansion s f a b c := by
  refine ⟨_,h,?_⟩
  filter_upwards [s.hn] with i hi
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hi)]
  ring

lemma quadratic (h : Tendsto (fun i => (f i-a)/s.d i^2) s.l (𝓝 c)) :
    Expansion s f a 0 c := of_limit (by simpa using h)

lemma congr (h : Expansion s f a b c) (he : f =ᶠ[s.l] g) :
    Expansion s g a b c := by
  obtain ⟨u,hu,he'⟩ := h
  exact ⟨_,hu,he.and he' |>.mono fun _ hi => hi.1.symm.trans hi.2⟩

lemma coeff (h : Expansion s f a b c) (h0 : a = x) (h1 : b = y) (h2 : c = z) :
    Expansion s f x y z := h0 ▸ h1 ▸ h2 ▸ h

lemma limit (h : Expansion s f a b c) : Tendsto f s.l (𝓝 a) := by
  obtain ⟨u,hu,he⟩ := h
  have ht := ((s.ht.const_mul b).const_add a).add (hu.mul (s.ht.pow 2))
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,add_zero,add_zero] at ht
  exact ht.congr' (he.mono fun _ hi => hi.symm)

lemma quotient (h : Expansion s f a b c) :
    Tendsto (fun i => (f i-a-b*s.d i)/s.d i^2) s.l (𝓝 c) := by
  obtain ⟨u,hu,he⟩ := h
  apply hu.congr'
  filter_upwards [s.hn,he] with i hi he'
  rw [he',eq_div_iff (pow_ne_zero 2 hi)]
  ring

lemma lower {s : Scale ι ℝ} [s.l.NeBot] {f : ι → ℝ} {a c : ℝ}
    (h : Expansion s f a 0 c) (hp : ∀ᶠ i in s.l, a ≤ f i) : 0 ≤ c := by
  apply ge_of_tendsto h.quotient
  filter_upwards [hp] with i hi
  rw [zero_mul,sub_zero]
  exact div_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)

lemma add (h : Expansion s f a b c) (h' : Expansion s g x y z) :
    Expansion s (fun i => f i + g i) (a+x) (b+y) (c+z) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  refine ⟨_,hu.add hv,?_⟩
  filter_upwards [he,he'] with i hi hi'
  rw [hi,hi']; ring

lemma sub (h : Expansion s f a b c) (h' : Expansion s g x y z) :
    Expansion s (fun i => f i - g i) (a-x) (b-y) (c-z) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  refine ⟨_,hu.sub hv,?_⟩
  filter_upwards [he,he'] with i hi hi'
  rw [hi,hi']; ring

lemma mul (h : Expansion s f a b c) (h' : Expansion s g x y z) :
    Expansion s (fun i => f i * g i) (a*x) (b*x+a*y) (c*x+b*y+a*z) := by
  have hg := h'.limit
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  have ht := ((hu.mul hg).add (((hv.mul s.ht).const_add y).const_mul b)).add (hv.const_mul a)
  rw [mul_zero,add_zero] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [he,he'] with i hi hi'
  rw [hi,hi']; ring

lemma const_mul (h : Expansion s f a b c) (x : 𝕜) :
    Expansion s (fun i => x * f i) (x*a) (x*b) (x*c) := by
  simpa only [zero_mul,zero_add] using (const s x).mul h

lemma mul_const (h : Expansion s f a b c) (x : 𝕜) :
    Expansion s (fun i => f i * x) (a*x) (b*x) (c*x) := by
  simpa only [mul_zero,add_zero] using h.mul (const s x)

lemma add_const (h : Expansion s f a b c) (x : 𝕜) :
    Expansion s (fun i => f i + x) (a+x) b c := by simpa using h.add (const s x)

lemma const_add (h : Expansion s f a b c) (x : 𝕜) :
    Expansion s (fun i => x + f i) (x+a) b c := by simpa using (const s x).add h

lemma div_const (h : Expansion s f a b c) (x : 𝕜) :
    Expansion s (fun i => f i / x) (a/x) (b/x) (c/x) := by
  simpa only [div_eq_mul_inv] using h.mul_const x⁻¹

lemma sq (h : Expansion s f a b c) :
    Expansion s (fun i => f i^2) (a^2) (2*a*b) (2*a*c+b^2) := by
  simp only [pow_two]
  exact (h.mul h).coeff rfl (by ring) (by ring)

lemma div (h : Expansion s f a b c) (h' : Expansion s g x y z) (hx : x ≠ 0) :
    Expansion s (fun i => f i/g i) (a/x) ((b-a/x*y)/x)
      ((c-a/x*z-(b-a/x*y)/x*y)/x) := by
  have hg := h'.limit
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  have ht := ((hu.sub (hv.const_mul (a/x))).sub
    (((hv.mul s.ht).const_add y).const_mul ((b-a/x*y)/x))).div hg hx
  rw [mul_zero,add_zero] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [he,he',hg.eventually_ne hx] with i hi hi' hn
  apply mul_right_cancel₀ hn
  rw [div_mul_cancel₀ _ hn,add_mul,mul_right_comm _ (s.d i^2) (g i),
    Pi.div_apply,div_mul_cancel₀ _ hn,hi,hi']
  field_simp
  ring

lemma sum {α : Type*} {F : α → ι → 𝕜} {A B C : α → 𝕜}
    (t : Finset α) (h : ∀ j ∈ t, Expansion s (F j) (A j) (B j) (C j)) :
    Expansion s (fun i => ∑ j ∈ t, F j i) (∑ j ∈ t, A j) (∑ j ∈ t, B j) (∑ j ∈ t, C j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const s 0
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Expansion
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
open Filter Set
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι 𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

lemma second_coefficient {F : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 F x) :
    deriv (deriv F) x = 2 * deriv (dslope F x) x := by
  let G := dslope F x
  have hg := hf.dslope x
  have he : deriv F =ᶠ[𝓝 x] (fun y => G y + (y-x)*deriv G y) := by
    filter_upwards [hg.eventually_analyticAt] with y hy
    have hd := (((hasDerivAt_id' y).sub_const x).mul hy.differentiableAt.hasDerivAt).add_const (F x)
    have hf' : (fun z => (z-x)*dslope F x z + F x) = F := by
      ext1 z
      have h := sub_smul_dslope F x z
      rw [smul_eq_mul] at h
      rw [h,sub_add_cancel]
    simp only [Pi.mul_apply,hf',one_mul] at hd
    exact hd.deriv
  rw [he.deriv_eq]
  have hx := hg.differentiableAt.hasDerivAt
  have hx' := hg.deriv.differentiableAt.hasDerivAt
  apply (hx.add (((hasDerivAt_id' x).sub_const x).mul hx')).deriv.trans
  ring

namespace Expansion
variable {s : Scale ι 𝕜} {f : ι → 𝕜} {a b c : 𝕜}

lemma analytic [CharZero 𝕜] (h : Expansion s f a b c) {F : 𝕜 → 𝕜} (hd : AnalyticAt 𝕜 F a) :
    Expansion s (fun i => F (f i)) (F a) (deriv F a * b)
      (deriv F a * c + deriv (deriv F) a * b^2 / 2) := by
  let G := dslope F a
  let H := dslope G a
  have ht : Tendsto (fun i => H (f i)) s.l (𝓝 (deriv G a)) := by
    simpa only [Function.comp_def,dslope_same] using
      ((hd.dslope a).dslope a).continuousAt.tendsto.comp h.limit
  obtain ⟨u,hu,he⟩ := h
  have hh := (hu.const_mul (deriv F a)).add (ht.mul (((hu.mul s.ht).const_add b).pow 2))
  rw [mul_zero,add_zero] at hh
  rw [second_coefficient hd,show 2 * deriv (dslope F a) a * b ^ 2 / 2 = deriv G a * b^2 by
    unfold G; ring]
  refine ⟨_,hh,?_⟩
  filter_upwards [he] with i hi
  have h1 := sub_smul_dslope F a (f i)
  have h2 := sub_smul_dslope G a (f i)
  rw [smul_eq_mul] at h1
  change (f i - a) * G (f i) = _ at h1
  rw [smul_eq_mul,show G a = deriv F a from dslope_same _ _] at h2
  rw [sub_eq_iff_eq_add'.mp h1.symm,sub_eq_iff_eq_add'.mp h2.symm,hi]
  unfold H
  ring

lemma exp {s : Scale ι ℝ} {f : ι → ℝ} {a b c : ℝ} (h : Expansion s f a b c) :
    Expansion s (fun i => Real.exp (f i)) (Real.exp a) (Real.exp a*b)
      (Real.exp a*(c+b^2/2)) := by
  have ht := h.analytic analyticAt_rexp
  simp only [Real.deriv_exp] at ht
  exact ht.coeff rfl rfl (by ring)

lemma log {s : Scale ι ℝ} {f : ι → ℝ} {a b c : ℝ} (h : Expansion s f a b c) (ha : 0 < a) :
    Expansion s (fun i => Real.log (f i)) (Real.log a) (b/a)
      (c/a-(b/a)^2/2) := by
  have ht := h.analytic (analyticAt_log ha)
  rw [show deriv Real.log = (fun y : ℝ => y⁻¹) from funext Real.deriv_log,
    (hasDerivAt_inv ha.ne').deriv] at ht
  exact ht.coeff rfl (by ring) (by simp only [div_eq_mul_inv,← inv_pow]; ring)

end Expansion

def Scale.complex (s : Scale ι ℝ) : Scale ι ℂ :=
  ⟨s.l, fun i => s.d i, by simpa using s.ht.ofReal, s.hn.mono fun _ h => Complex.ofReal_ne_zero.mpr h⟩

namespace Expansion

lemma ofReal {s : Scale ι ℝ} {f : ι → ℝ} {a b c : ℝ} (h : Expansion s f a b c) :
    Expansion s.complex (fun i => (f i:ℂ)) a b c := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,hu.ofReal,?_⟩
  filter_upwards [he] with i hi
  simp [Scale.complex,hi]

lemma re {s : Scale ι ℝ} {f : ι → ℂ} {a b c : ℂ} (h : Expansion s.complex f a b c) :
    Expansion s (fun i => (f i).re) a.re b.re c.re := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,Complex.continuous_re.continuousAt.tendsto.comp hu,?_⟩
  filter_upwards [he] with i hi
  simp only [hi,Complex.add_re,Scale.complex,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Function.comp_apply]

end Expansion
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-!
Coefficients for the two boundary growth directions.
The weights at the active ends are 5/8. The middle point has a variable
weight determined by the desired number of Brownian arms.
-/

open Filter Set Real
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def middle (r : ℝ) := r*(3*r+4)/32
def arms (r : ℝ) := (r+4)*(3*r+16)/32
def exponent (r : ℝ) := 5/48 + 3/64*(r+2)*(r+6)
def force (k : ℝ) := 2/3*(√(24*k+1)-1)-4
def rate (k : ℝ) := k/2 - (1+√(24*k+1))/24

lemma collapse (r : ℝ) : 5/8 + 5/8 + middle r + 3/4 + 3*r/8 + 3*r/8 = arms r := by
  unfold middle arms
  ring

lemma chosen_force {k : ℝ} (h : 4 ≤ k) (h' : k ≤ 6) :
    1 < force k ∧ force k < 4 ∧ arms (force k) = k ∧ exponent (force k) = rate k := by
  have hk := Real.sq_sqrt (show 0 ≤ 24*k+1 by linarith)
  have hp := Real.sqrt_nonneg (24*k+1)
  unfold force arms exponent rate
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

def leftLog (x : ℝ) := -Real.log (1+x^2)/2
def pairLog (x y : ℝ) := Real.log (y-x)+leftLog x+leftLog y

structure Marks where
  R : ℝ
  a : ℝ
  b : ℝ
  g : ℝ
  y : ℝ
  v : ℝ
  p : ℝ
  q : ℝ

namespace Marks
variable (m : Marks)

def lz (r : ℝ) := 3/4 * leftLog m.y + 3*r/8*(leftLog m.v + pairLog m.v m.y)

def logValue (r : ℝ) := exponent r * Real.log m.R +
  5/8*(Real.log m.a + Real.log m.b) + middle r * Real.log m.g + m.lz r

def value (r : ℝ) := Real.exp (m.logValue r)

def penalty (L : ℝ) := L * Real.log m.R -
  12*(leftLog m.y + leftLog m.v + pairLog m.v m.y) -
  (leftLog m.p + leftLog m.q + pairLog m.y m.p + pairLog m.y m.q)

def size := m.y^2+m.v^2+m.p^2+m.q^2

def raw (r w : ℝ) := 5/4*w + m.a*(3/4*m.y + 3*r/8*m.v)

def slopeCost := -(12*(m.y + m.v) + m.p + m.q)

end Marks

def strike (a w c : ℝ) := a^2*(c^2/6-1/3)-5*a*w*c/6
def other (a c t : ℝ) := -(a^2*(1+c*t))/2
def passiveDrift (a y Y : ℝ) := (1+Y^2-a^2*(1+y^2))/2
def commonDrift (r Y V : ℝ) :=
  -exponent r + 5/48 + 5/16*(1+Y^2)+middle r/2*(1+V^2)

def costDrift (r y v p q : ℝ) :=
  12*(2/3*y^2+(1/6+r/4)*v^2+r/4*y*v-7/6)+
    p^2/6+r/4*v*p-5/6+q^2/6+r/4*v*q-5/6

def growthGain (L r : ℝ) (m : Marks) :=
  L*(m.a^2-1) - m.a^2 * costDrift r m.y m.v m.p m.q

lemma balance (r w Y V : ℝ) (m : Marks) :
    exponent r * (m.a^2-1) +
    5/8*((1-m.a^2-5*w^2)/6+passiveDrift m.a m.y Y) + middle r * passiveDrift m.a m.v V +
    (3/4 * strike m.a w m.y + 3*r/8*(strike m.a w m.v + other m.a m.v m.y)) +
    (m.raw r w)^2/3 = commonDrift r Y V := by
  unfold exponent passiveDrift middle strike other Marks.raw commonDrift
  unfold exponent middle
  ring

lemma cost_formula (L r w : ℝ) (m : Marks) :
    L * (m.a^2-1) - 12*(strike m.a w m.y + strike m.a w m.v + other m.a m.v m.y) -
      (strike m.a w m.p + strike m.a w m.q + other m.a m.y m.p + other m.a m.y m.q) +
      2/3 * m.raw r w * m.a * m.slopeCost = growthGain L r m := by
  unfold strike other Marks.raw Marks.slopeCost growthGain costDrift
  ring

lemma cost_lower {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 4) (y v p q : ℝ) :
    (y^2+v^2+p^2+q^2)/24 - 16 ≤ costDrift r y v p q := by
  have h0 : (y^2+v^2+p^2+q^2)/24 - 16 ≤ costDrift 0 y v p q := by
    unfold costDrift
    nlinarith [sq_nonneg y,sq_nonneg v,sq_nonneg p,sq_nonneg q]
  have h4 : (y^2+v^2+p^2+q^2)/24 - 16 ≤ costDrift 4 y v p q := by
    unfold costDrift
    nlinarith [sq_nonneg (y+v),sq_nonneg (p+4*v),sq_nonneg (q+4*v),
      sq_nonneg y,sq_nonneg v,sq_nonneg p,sq_nonneg q]
  have he : 4*costDrift r y v p q =
      (4-r)*costDrift 0 y v p q + r*costDrift 4 y v p q := by unfold costDrift; ring
  linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hr'),mul_le_mul_of_nonneg_left h4 hr]

lemma gain_upper {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 4) (L : ℝ) (m : Marks)
    (ha : m.a^2 ≤ 1) :
    growthGain L r m ≤ 16 - (L*(1-m.a^2)+m.a^2*m.size/24) := by
  have h := mul_le_mul_of_nonneg_left (cost_lower hr hr' m.y m.v m.p m.q) (sq_nonneg m.a)
  unfold growthGain Marks.size
  linarith

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
open Filter Set Real
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι : Type}

structure Motion (s : Scale ι ℝ) (m : Marks) (M : ι → Marks) (w k Y V : ℝ) : Prop where
  var : k^2 = 2/3
  innerRadius : Expansion s (fun i => log (M i).R) (log m.R) 0 (m.a^2-1)
  driver : Expansion s (fun i => log (M i).a) (log m.a) (2*k*w) ((1-m.a^2-5*w^2)/6)
  second : Expansion s (fun i => log (M i).b) (log m.b) 0 (passiveDrift m.a m.y Y)
  center : Expansion s (fun i => log (M i).g) (log m.g) 0 (passiveDrift m.a m.v V)
  y : Expansion s (fun i => leftLog (M i).y) (leftLog m.y) (m.a*k*m.y) (strike m.a w m.y)
  v : Expansion s (fun i => leftLog (M i).v) (leftLog m.v) (m.a*k*m.v) (strike m.a w m.v)
  p : Expansion s (fun i => leftLog (M i).p) (leftLog m.p) (m.a*k*m.p) (strike m.a w m.p)
  q : Expansion s (fun i => leftLog (M i).q) (leftLog m.q) (m.a*k*m.q) (strike m.a w m.q)
  vy : Expansion s (fun i => pairLog (M i).v (M i).y) (pairLog m.v m.y) 0 (other m.a m.v m.y)
  yp : Expansion s (fun i => pairLog (M i).y (M i).p) (pairLog m.y m.p) 0 (other m.a m.y m.p)
  yq : Expansion s (fun i => pairLog (M i).y (M i).q) (pairLog m.y m.q) 0 (other m.a m.y m.q)

namespace Motion
variable {s : Scale ι ℝ} {m : Marks} {M : ι → Marks} {w k Y V : ℝ}
  (h : Motion s m M w k Y V)
include h

lemma log_value (r : ℝ) :
    Expansion s (fun i => (M i).logValue r) (m.logValue r) (k*m.raw r w)
      (commonDrift r Y V - (m.raw r w)^2/3) := by
  have hz := (h.y.const_mul (3/4)).add ((h.v.add h.vy).const_mul (3*r/8))
  have hm := (((h.innerRadius.const_mul (exponent r)).add ((h.driver.add h.second).const_mul (5/8))).add
    (h.center.const_mul (middle r))).add hz
  exact hm.coeff rfl (by unfold Marks.raw; ring) (eq_sub_of_add_eq (balance r w Y V m))

lemma value (r : ℝ) :
    Expansion s (fun i => (M i).value r) (m.value r) (m.value r*(k*m.raw r w))
      (m.value r*commonDrift r Y V) := by
  apply (h.log_value r).exp.coeff rfl rfl
  rw [mul_pow,h.var]
  unfold Marks.value
  ring

lemma penalty (L r : ℝ) :
    Expansion s (fun i => (M i).penalty L) (m.penalty L) (k*m.a*m.slopeCost)
      (growthGain L r m - 2/3*m.raw r w*m.a*m.slopeCost) := by
  have he := (h.innerRadius.const_mul L).sub (((h.y.add h.v).add h.vy).const_mul 12)
  have hf := he.sub (((h.p.add h.q).add h.yp).add h.yq)
  exact hf.coeff rfl (by unfold Marks.slopeCost; ring)
    (eq_sub_of_add_eq (cost_formula L r w m))

def objective (m : Marks) (r c L ε : ℝ) := m.value r * (c+ε*m.penalty L)
def linear (m : Marks) (w r c L ε : ℝ) :=
  m.value r * (m.raw r w*(c+ε*m.penalty L)+ε*m.a*m.slopeCost)

lemma weighted (r c L ε : ℝ) :
    Expansion s (fun i => objective (M i) r c L ε) (objective m r c L ε)
      (k*linear m w r c L ε) (commonDrift r Y V * objective m r c L ε+ε*m.value r*growthGain L r m) := by
  have he := (h.value r).mul (((h.penalty L r).const_mul ε).const_add c)
  apply he.coeff rfl (by unfold linear; ring)
  unfold objective
  have he' := congrArg (fun x : ℝ => ε*m.value r*m.raw r w*m.a*m.slopeCost*x) h.var
  linear_combination he'

end Motion

def BothSteps (s : Scale ι ℝ) (m : Marks) (f g : ι → Marks) (Y V : ℝ) :=
  ∃ w k : ℝ, Motion s m f w k Y V ∧ Motion s m g w (-k) Y V

lemma BothSteps.mean {s : Scale ι ℝ} {m : Marks} {f g : ι → Marks} {Y V : ℝ}
    (h : BothSteps s m f g Y V) (r c L ε : ℝ) :
    Expansion s (fun i => (Motion.objective (f i) r c L ε + Motion.objective (g i) r c L ε)/2)
      (Motion.objective m r c L ε) 0
      (commonDrift r Y V * Motion.objective m r c L ε+ε*m.value r*growthGain L r m) := by
  obtain ⟨w,k,hf,hg⟩ := h
  exact (((hf.weighted r c L ε).add (hg.weighted r c L ε)).div_const 2).coeff
    (by ring) (by ring) (by ring)

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The two kinds of boundary distances in real projective coordinates. -/
open Set Filter Real
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma charge_positive (x : ℝ) : 0 < 1+x^2 := by positivity

lemma tilt_factor (e x : ℝ) (h : 0 < 1+x*e) :
    1+tilt e x^2 = (1+x^2)*(1+e^2)/(1+x*e)^2 := by
  unfold tilt
  field_simp
  ring

lemma tilt_log (e x : ℝ) (h : 0 < 1+x*e) :
    leftLog (tilt e x) = leftLog x+leftLog e+log (1+x*e) := by
  unfold leftLog
  rw [tilt_factor e x h,log_div (by positivity) (by positivity),
    log_mul (charge_positive x).ne' (charge_positive e).ne',log_pow]
  norm_num
  ring

lemma tilt_pair (e x y : ℝ) (h : 0 < 1+x*e) (h' : 0 < 1+y*e) (hxy : x < y) :
    pairLog (tilt e x) (tilt e y) = pairLog x y := by
  have he : tilt e y - tilt e x = (y-x)*(1+e^2)/((1+x*e)*(1+y*e)) := by
    unfold tilt
    rw [div_sub_div _ _ h'.ne' h.ne',mul_comm (1+y*e) (1+x*e)]
    congr 1
    ring
  have hp := sub_pos.mpr hxy
  rw [pairLog,tilt_log e x h,tilt_log e y h',he,log_div (by positivity) (by positivity),
    log_mul hp.ne' (charge_positive e).ne',log_mul h.ne' h'.ne',pairLog]
  unfold leftLog
  ring

variable {ι : Type} {s : Scale ι ℝ} {a k w t u : ℝ} {T U E : ι → ℝ}

def Carried (s : Scale ι ℝ) (a t : ℝ) (T : ι → ℝ) := Expansion s T t 0 (a^2*drag t)
def Jump (s : Scale ι ℝ) (a k w : ℝ) (e : ι → ℝ) :=
  Expansion s e 0 (a*k) (-5*a*w/6)

namespace Carried

lemma left (ht : Carried s a t T) :
    Expansion s (fun i => leftLog (T i)) (leftLog t) 0 (a^2*t^2/2) := by
  have he := ((((Expansion.sq ht).const_add 1).log (charge_positive t)).const_mul (-1)).div_const 2
  unfold leftLog
  simp only [neg_one_mul] at he
  refine he.coeff rfl (by ring) ?_
  have hp := charge_positive t
  unfold drag
  field_simp
  ring

lemma between (ht : Carried s a t T) (hu : Carried s a u U) (htu : t < u) :
    Expansion s (fun i => pairLog (T i) (U i)) (pairLog t u) 0 (other a t u) := by
  have he := ((((Expansion.sub hu ht).log (sub_pos.mpr htu)).add ht.left).add hu.left)
  refine he.coeff rfl (by ring) ?_
  have hp := sub_pos.mpr htu
  unfold other drag
  field_simp
  ring

lemma ready (ht : Carried s a t T) (he : Jump s a k w E) :
    ∀ᶠ i in s.l, 0 < 1+T i*E i := by
  have h := ((Expansion.mul ht he).const_add 1).limit
  rw [mul_zero,add_zero] at h
  exact h.eventually (lt_mem_nhds zero_lt_one)

lemma jump_left (ht : Carried s a t T) (he : Jump s a k w E) (hk : k^2 = 2/3) :
    Expansion s (fun i => leftLog (tilt (E i) (T i))) (leftLog t) (a*k*t) (strike a w t) := by
  have he' := ((((Expansion.sq he).const_add 1).log (charge_positive 0)).const_mul (-1)).div_const 2
  have hm := ((Expansion.mul ht he).const_add 1).log (by simp)
  have hh := (ht.left.add he').add hm
  apply Expansion.congr (hh.coeff ?_ ?_ ?_)
  · filter_upwards [ht.ready he] with i hi
    rw [tilt_log _ _ hi,neg_one_mul]
    rfl
  · simp
  · ring
  · unfold strike
    simp only [mul_zero,zero_add,add_zero,div_one,zero_div,zero_mul]
    linear_combination -(a^2*(1+t^2)/2)*hk

lemma jump_pair (ht : Carried s a t T) (hu : Carried s a u U)
    (he : Jump s a k w E) (htu : t < u) :
    Expansion s (fun i => pairLog (tilt (E i) (T i)) (tilt (E i) (U i)))
      (pairLog t u) 0 (other a t u) := by
  apply (ht.between hu htu).congr
  filter_upwards [ht.ready he,hu.ready he,
    (Expansion.limit ht).eventually_lt (Expansion.limit hu) htu] with i hi hj h
  exact (tilt_pair _ _ _ hi hj h).symm

end Carried

lemma jump_log {A : ι → ℝ} (ha : 0 < a) (hk : k^2 = 2/3)
    (h : Expansion s A a (2*a*w*k) ((a-a^3)/6+a*w^2/2)) :
    Expansion s (fun i => log (A i)) (log a) (2*k*w) ((1-a^2-5*w^2)/6) := by
  apply (h.log ha).coeff rfl (by field_simp)
  rw [show 2*a*w*k/a = 2*k*w by field_simp,mul_pow,mul_pow,hk]
  field_simp
  ring

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-!
First-order change of a holomorphic coordinate upon removing a short slit.
Using divided differences makes the removable singularity explicit.
-/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def correction (G : ℂ → ℂ) (z : ℂ) :=
  (-dslope G 0 z * (1+G 0 / G z) - (1+z^2)*deriv G z + z*G z*((G 0)^2-1))/2

lemma correction_holo {G : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ G z) (hn : G z ≠ 0) :
    AnalyticAt ℂ (correction G) z := by
  have hd := h.deriv
  have hs := h.dslope 0
  unfold correction
  fun_prop (disch := first | exact hn | norm_num)

lemma correction_zero {G : ℂ → ℂ} (hn : G 0 ≠ 0) :
    correction G 0 = -3 * deriv G 0 / 2 := by
  rw [correction,dslope_same,div_self hn]
  ring

lemma correction_deriv {G : ℂ → ℂ} (h : AnalyticAt ℂ G 0) (hn : G 0 ≠ 0) :
    deriv (correction G) 0 =
      -deriv (deriv G) 0 + (deriv G 0)^2/(2*G 0) + G 0*((G 0)^2-1)/2 := by
  have hG := h.differentiableAt.hasDerivAt
  have hs := (h.dslope 0).differentiableAt.hasDerivAt
  have hg := h.deriv.differentiableAt.hasDerivAt
  have hi := hasDerivAt_id' (0:ℂ)
  have ht := (hs.neg.mul (((hasDerivAt_const (0:ℂ) (G 0)).div hG hn).const_add 1)).sub
    (((hi.pow 2).const_add 1).mul hg)
  have hu := (ht.add ((hi.mul hG).mul_const ((G 0)^2-1))).div_const 2
  apply hu.deriv.trans
  simp only [Pi.neg_apply,Pi.div_apply,Pi.pow_apply,dslope_same]
  rw [second_coefficient h]
  field_simp
  ring

lemma deriv_factor {D : ℂ → ℂ} (h0 : D 0 = 0) {z : ℂ} (hd : AnalyticAt ℂ D z) :
    deriv D z = dslope D 0 z + z*deriv (dslope D 0) z := by
  have hh := (hasDerivAt_id' z).mul (hd.dslope 0).differentiableAt.hasDerivAt
  have he : (fun w => w * dslope D 0 w) = D := by
    ext1 w
    rw [slope_difference_zero,h0,sub_zero]
  change ((fun z : ℂ => z) * dslope D 0) = D at he
  simpa only [he,one_mul] using hh.deriv

lemma third_factor {D : ℂ → ℂ} (h0 : D 0 = 0) (hd : AnalyticAt ℂ D 0) :
    deriv (deriv (deriv D)) 0 = 3 * deriv (deriv (dslope D 0)) 0 := by
  let G := dslope D 0
  have hg := hd.dslope 0
  have he : deriv (deriv D) =ᶠ[𝓝 0] fun z => 2*deriv G z + z*deriv (deriv G) z := by
    filter_upwards [hd.eventually_analyticAt] with z hz
    have hh : deriv D =ᶠ[𝓝 z] (fun w => G w + w * deriv G w) :=
      hz.eventually_analyticAt.mono fun _ hw => deriv_factor h0 hw
    have ht := (hz.dslope 0).differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' z).mul (hz.dslope 0).deriv.differentiableAt.hasDerivAt)
    rw [hh.deriv_eq]
    apply ht.deriv.trans
    unfold G
    ring
  have ht := (hg.deriv.differentiableAt.hasDerivAt.const_mul 2).add
    ((hasDerivAt_id' (0:ℂ)).mul hg.deriv.deriv.differentiableAt.hasDerivAt)
  rw [he.deriv_eq]
  apply ht.deriv.trans
  ring

lemma correction_at {D : ℂ → ℂ} {z : ℂ} (h0 : D 0 = 0) (hd : AnalyticAt ℂ D z)
    (hz : z ≠ 0) (hn : D z ≠ 0) :
    correction (dslope D 0) z =
      -(1+z^2)/(2*z)*deriv D z + (deriv D 0)^2/2*(D z+(D z)⁻¹) := by
  have he := slope_difference_zero D z
  rw [h0,sub_zero] at he
  have hn' : dslope D 0 z ≠ 0 := right_ne_zero_of_mul (he.trans_ne hn)
  have he' := slope_difference_zero (dslope D 0) z
  rw [dslope_same] at he'
  have he'' : dslope (dslope D 0) 0 z = (dslope D 0 z - deriv D 0)/z :=
    (eq_div_iff hz).mpr ((mul_comm _ _).trans he')
  rw [correction,he'',dslope_same,deriv_factor h0 hd,← he]
  field_simp
  ring

lemma port_deriv {z : ℂ} (hz : 1+z ≠ 0) : HasDerivAt port (-2*I/(1+z)^2) z := by
  have h := hasDerivAt_id' z
  have ht := (((h.const_sub 1).div (h.const_add 1) hz).const_mul I)
  apply ht.congr_deriv
  ring

lemma cay_deriv {z : ℂ} (hz : I+z ≠ 0) : HasDerivAt cay (-2*I/(I+z)^2) z := by
  have h := hasDerivAt_id' z
  have ht := ((h.const_sub I).div (h.const_add I) hz)
  apply ht.congr_deriv
  ring

lemma port_speed {z : ℂ} (hz : 1+z ≠ 0) (hn : z ≠ 1) :
    (-2*I/(1+z)^2)*(z*((1+z)/(1-z))) = (port z+(port z)⁻¹)/2 := by
  have h1 := sub_ne_zero.mpr (Ne.symm hn)
  unfold port
  field_simp
  ring_nf
  simp only [I_sq]
  ring

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Passing a uniform first variation on a circle to the derivative at its center. -/

open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {R : ℝ} {x : ℂ} {f : ι → ℂ → ℂ}

lemma circle_bound (hr : 0 < R)
    (hd : ∀ᶠ i in (u : Filter ι), AnalyticOnNhd ℂ (f i) (closedBall x R))
    (hs : ∀ w : ι → ℂ, (∀ᶠ i in (u : Filter ι), w i ∈ sphere x R) →
      Tendsto (fun i => f i (w i)) u (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (u : Filter ι), ∀ z ∈ closedBall x R, ‖f i z‖ ≤ ε := by
  have hb : ∀ᶠ i in (u : Filter ι), ∀ z ∈ sphere x R, ‖f i z‖ ≤ ε := by
    apply ultra_forall
    intro w hw
    filter_upwards [ev_norm_lt (hs w hw) (by rwa [norm_zero] : ‖(0:ℂ)‖ < ε)]
      with i hi using hi.le
  filter_upwards [hb,hd] with i hi ha
  intro z hz
  have hf : DiffContOnCl ℂ (f i) (ball x R) :=
    ⟨(ha.differentiableOn).mono ball_subset_closedBall,
      ha.continuousOn.mono closure_ball_subset_closedBall⟩
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf _
    (show z ∈ closure (ball x R) by rwa [closure_ball x hr.ne'])
  rwa [frontier_ball _ hr.ne']

lemma circle_pass (hr : 0 < R)
    (hd : ∀ᶠ i in (u : Filter ι), AnalyticOnNhd ℂ (f i) (closedBall x R))
    (hs : ∀ w : ι → ℂ, (∀ᶠ i in (u : Filter ι), w i ∈ sphere x R) →
      Tendsto (fun i => f i (w i)) u (𝓝 0))
    {v : ι → ℂ} (hv : Tendsto v u (𝓝 x)) :
    Tendsto (fun i => f i (v i)) u (𝓝 0) ∧
      Tendsto (fun i => deriv (f i) (v i)) u (𝓝 0) := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [circle_bound hr hd hs (half_pos he),
      hv.eventually (closedBall_mem_nhds x hr)] with i hi hi'
    rw [dist_zero_right]
    exact (hi _ hi').trans_lt (half_lt_self he)
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [circle_bound hr hd hs (by positivity : 0 < ε*R/8),hd,
      hv.eventually (ball_mem_nhds x (half_pos hr))] with i hi ha hi'
    have hh : BoundedHol (f i) x R (ε*R/8) :=
      ⟨ha.differentiableOn.mono ball_subset_closedBall,
        fun z hz => hi _ (ball_subset_closedBall hz)⟩
    rw [dist_zero_right]
    exact ((hh.derivative hr).bound _ hi').trans_lt
      (by rw [div_lt_iff₀ (half_pos hr)]; nlinarith)

structure Variation (l : Filter ι) (d : ι → ℂ) (x : ℂ)
    (D : ℂ → ℂ) (E : ι → ℂ → ℂ) (H : ℂ → ℂ) : Prop where
  value : ∀ w : ι → ℂ, Tendsto w l (𝓝 x) →
    Tendsto (fun i => (E i (w i)-D (w i))/(d i)^2) l (𝓝 (H x))
  derivative : ∀ w : ι → ℂ, Tendsto w l (𝓝 x) →
    Tendsto (fun i => (deriv (E i) (w i)-deriv D (w i))/(d i)^2) l (𝓝 (deriv H x))

lemma variation_circle {D H : ℂ → ℂ} {E : ι → ℂ → ℂ} {d : ι → ℂ}
    (hr : 0 < R) (hd : AnalyticOnNhd ℂ D (closedBall x R))
    (he : ∀ᶠ i in (u : Filter ι), AnalyticOnNhd ℂ (E i) (closedBall x R))
    (hh : AnalyticOnNhd ℂ H (closedBall x R))
    (hs : ∀ w : ι → ℂ, (∀ᶠ i in (u : Filter ι), w i ∈ sphere x R) →
      Tendsto (fun i => (E i (w i) - D (w i))/(d i)^2 - H (w i)) u (𝓝 0)) :
    Variation (u : Filter ι) d x D E H := by
  let F (i : ι) (z : ℂ) := (E i z - D z)/(d i)^2 - H z
  have hf : ∀ᶠ i in (u : Filter ι), AnalyticOnNhd ℂ (F i) (closedBall x R) := by
    filter_upwards [he] with i hi
    intro z hz
    unfold F
    simp only [div_eq_mul_inv]
    exact (((hi z hz).sub (hd z hz)).mul analyticAt_const).sub (hh z hz)
  have ha := hh x (mem_closedBall_self hr.le)
  constructor
  · intro w hw
    have h := (circle_pass hr hf hs hw).1.add (ha.continuousAt.tendsto.comp hw)
    rw [zero_add] at h
    simpa only [F,Function.comp_def,sub_add_cancel] using h
  intro w hw
  have h := (circle_pass hr hf hs hw).2.add (ha.deriv.continuousAt.tendsto.comp hw)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [he,hw.eventually (closedBall_mem_nhds x hr)] with i hi hw'
  have ht := ((((hi _ hw').differentiableAt.hasDerivAt.sub
    (hd _ hw').differentiableAt.hasDerivAt).div_const (d i^2)).sub
      (hh _ hw').differentiableAt.hasDerivAt)
  have he' : deriv (F i) (w i) = (deriv (E i) (w i)-deriv D (w i))/d i^2-deriv H (w i) :=
    ht.deriv
  rw [he',Function.comp_apply,sub_add_cancel]

variable {s : Scale ι ℂ} {E : ι → ℂ → ℂ} {D H : ℂ → ℂ} {v : ι → ℂ} {a b : ℂ}

lemma variation_expansion (h : Variation s.l s.d x D E H)
    (hv : Expansion s v x a b) (hd : AnalyticAt ℂ D x) :
    Expansion s (fun i => E i (v i)) (D x) (deriv D x * a)
      (deriv D x*b+deriv (deriv D) x*a^2/2+H x) ∧
    Expansion s (fun i => deriv (E i) (v i)) (deriv D x) (deriv (deriv D) x * a)
      (deriv (deriv D) x*b+deriv (deriv (deriv D)) x*a^2/2+deriv H x) := by
  have ht := hv.analytic hd
  have ht' := hv.analytic hd.deriv
  constructor
  · apply Expansion.of_limit
    apply (ht.quotient.add (h.value v hv.limit)).congr'
    exact Eventually.of_forall fun _ => by ring
  apply Expansion.of_limit
  apply (ht'.quotient.add (h.derivative v hv.limit)).congr'
  exact Eventually.of_forall fun _ => by ring

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Transfer of the small-hull expansion through a fixed analytic chart. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {R m C : ℝ} {P : ι → TwoCharts R 2 m C} {Z : ℂ → ℂ}

structure ChartFamily (P : ι → TwoCharts R 2 m C) (u : Ultrafilter ι) (Z : ℂ → ℂ) : Prop where
  hr : 0 < R
  hm : 0 < m
  fixed : ∀ i, (P i).Z = Z
  shrink : Tendsto (fun i => (P i).d) u (𝓝 0)

def planar (Z : ℂ → ℂ) := port ∘ Z

lemma planar_rate {Z : ℂ → ℂ} (h : Z 0 = 1) (hd : AnalyticAt ℂ Z 0) :
    (deriv (planar Z) 0)^2 = -(deriv Z 0 ^ 2)/4 := by
  have hn : 1 + Z 0 ≠ 0 := by rw [h]; norm_num
  rw [planar,deriv_comp 0 (port_diff hn) hd.differentiableAt,(port_deriv hn).deriv,h,
    mul_pow,div_pow,mul_pow,I_sq]
  ring

namespace ChartFamily
variable (f : ChartFamily P u Z)
include f

lemma one : Z 0 = 1 := by
  obtain ⟨i⟩ := (inferInstance : (u : Filter ι).NeBot).nonempty
  rw [← f.fixed i,(P i).one]

lemma bound : BoundedHol Z 0 (4*R) 2 := by
  obtain ⟨i⟩ := (inferInstance : (u : Filter ι).NeBot).nonempty
  rw [← f.fixed i]
  exact (P i).zBound

lemma deriv_ne : deriv Z 0 ≠ 0 := by
  obtain ⟨i⟩ := (inferInstance : (u : Filter ι).NeBot).nonempty
  rw [← f.fixed i]
  exact (P i).deriv_ne f.hr f.hm

lemma low {z : ℂ} (hz : z ∈ closedBall 0 R) : dslope Z 0 z ≠ 0 := by
  obtain ⟨i⟩ := (inferInstance : (u : Filter ι).NeBot).nonempty
  rw [← f.fixed i]
  exact norm_pos_iff.mp (f.hm.trans_le ((P i).low z
    (closedBall_subset_ball (by linarith [f.hr] : R < 2*R) hz)))

lemma hol : AnalyticOnNhd ℂ Z (closedBall 0 R) := fun _ hz =>
  f.bound.diff.analyticAt (isOpen_ball.mem_nhds
    (closedBall_subset_ball (by linarith [f.hr] : R < 4*R) hz))

lemma qHol (i : ι) : AnalyticOnNhd ℂ (P i).Q (closedBall 0 R) := fun _ hz =>
  (P i).qDiff.analyticAt (isOpen_ball.mem_nhds
    (closedBall_subset_ball (by linarith [f.hr] : R < 2*R) hz))

lemma close {z : ℂ} (hz : z ∈ closedBall 0 R) : ‖Z z - 1‖ ≤ 1 := by
  have hr := f.hr
  have ht := f.bound.change (by positivity)
    (closedBall_subset_ball (by linarith : R < 4*R) hz)
  rw [f.one,sub_zero] at ht
  rw [mem_closedBall,dist_zero_right] at hz
  exact ht.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans (by field_simp; norm_num))

lemma plus {z : ℂ} (hz : z ∈ closedBall 0 R) : 1+Z z ≠ 0 := by
  intro he
  have hk := f.close hz
  rw [show Z z = -1 by linear_combination he] at hk
  norm_num [show (-1:ℂ)-1 = -2 by norm_num] at hk

lemma apart {z : ℂ} (hz : z ∈ closedBall 0 R) (hn : z ≠ 0) : Z z ≠ 1 := by
  have hh := slope_difference_zero Z z
  rw [f.one] at hh
  exact sub_ne_zero.mp (hh ▸ mul_ne_zero hn (f.low hz))

lemma planarHol : AnalyticOnNhd ℂ (planar Z) (closedBall 0 R) := by
  intro z hz
  have hd := f.hol z hz
  unfold planar Function.comp port
  fun_prop (disch := exact f.plus hz)

lemma rate :
    Tendsto (fun i => ((P i).A.tau:ℂ)/((P i).d:ℂ)^2) u
      (𝓝 ((deriv (planar Z) 0)^2)) := by
  rw [planar_rate f.one (f.hol _ (mem_closedBall_self f.hr.le))]
  exact TwoCharts.q_limit f.hr f.hm (P := P) f.shrink
    (by simp only [f.fixed]; exact tendsto_const_nhds)

lemma planarZero : planar Z 0 = 0 := by rw [planar,Function.comp_apply,f.one,port_one]

lemma planarLow {z : ℂ} (hz : z ∈ closedBall 0 R) : dslope (planar Z) 0 z ≠ 0 := by
  by_cases hn : z = 0
  · rw [hn,dslope_same]
    have h : (deriv (planar Z) 0)^2 ≠ 0 := by
      rw [planar_rate f.one (f.hol _ (mem_closedBall_self f.hr.le))]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 f.deriv_ne)) (by norm_num)
    exact fun h' => h (by rw [h']; simp)
  have h := slope_difference_zero (planar Z) z
  rw [f.planarZero,sub_zero] at h
  exact right_ne_zero_of_mul (h.trans_ne (mul_ne_zero I_ne_zero
    (div_ne_zero (sub_ne_zero.mpr (Ne.symm (f.apart hz hn))) (f.plus hz))))

lemma chart_step {w : ι → ℂ} {z : ℂ} (hw : ∀ᶠ i in (u : Filter ι), w i ∈ sphere 0 R)
    (hz : z ∈ sphere 0 R) (ht : Tendsto w u (𝓝 z)) :
    Tendsto (fun i => ((P i).Q (w i)-Z (w i))/((P i).d:ℂ)^2) u
      (𝓝 (-(1+z^2)/(z+z)*deriv Z z + Z z*((deriv (planar Z) 0)^2*((1+Z z)/(1-Z z))))) := by
  have hcl := sphere_subset_closedBall hz
  have hn : z ≠ 0 := by
    rw [mem_sphere,dist_zero_right] at hz
    exact norm_pos_iff.mp (f.hr.trans_eq hz.symm)
  have hp : ∀ᶠ i in (u : Filter ι), 0 < (P i).d := Eventually.of_forall fun i => (P i).pos
  let b (i : ι) := bend (P i).d (w i)
  have hb : Tendsto b u (𝓝 z) := bend_limit f.shrink ht hn
  have hq := bend_quotient f.shrink hp ht hn
  have hd := f.hol z hcl
  have h1 := refl_exp_limit (A := fun i => (P i).A) f.shrink hp
    (hd.continuousAt.tendsto.comp hb) (f.apart hcl hn) f.rate
  have hsub : ∀ᶠ i in (u : Filter ι), BoundedHol Z (w i) (2*R) 2 := by
    filter_upwards [hw] with i hi
    apply f.bound.mono
    intro v hv
    rw [mem_sphere] at hi
    rw [mem_ball] at hv ⊢
    linarith [f.hr,dist_triangle v (w i) 0]
  have hh := slope_shift (f := fun _ => Z) (y := b) (by linarith [f.hr]) hsub
    (by simpa only [sub_self] using hb.sub ht)
  have h2 : Tendsto (fun i => dslope Z (w i) (b i)) u (𝓝 (deriv Z z)) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      hh.add (hd.deriv.continuousAt.tendsto.comp ht)
  apply ((hq.mul h2).add h1).congr'
  filter_upwards [hw] with i hi
  rw [(P i).eq (w i) hi,f.fixed]
  have he := slope_difference Z (w i) (b i)
  simp only [Function.comp_apply]
  change (b i - w i) / _ * _ + ((P i).A.reflected (Z (b i))-Z (b i)) / _ = _
  rw [div_mul_eq_mul_div,he]
  unfold b
  ring

end ChartFamily
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Derivatives at the moving driver. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

namespace ChartFamily
variable {ι : Type} {u : Ultrafilter ι} {R m C : ℝ} {P : ι → TwoCharts R 2 m C} {Z : ℂ → ℂ}
    (f : ChartFamily P u Z)
include f

lemma q_converge {w : ι → ℂ} {z : ℂ} (hw : ∀ᶠ i in (u : Filter ι), w i ∈ sphere 0 R)
    (hz : z ∈ sphere 0 R) (ht : Tendsto w u (𝓝 z)) :
    Tendsto (fun i => (P i).Q (w i) - Z (w i)) u (𝓝 0) := by
  have h := (f.chart_step hw hz ht).mul (f.shrink.ofReal.pow 2)
  rw [ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
  exact h.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _
    (pow_ne_zero 2 (ofReal_ne_zero.mpr (P i).pos.ne')))

lemma q_plus :
    ∀ᶠ i in (u : Filter ι), ∀ z ∈ closedBall (0:ℂ) R, 1+(P i).Q z ≠ 0 := by
  have h := circle_bound (f := fun i z => (P i).Q z-Z z) (x := 0) f.hr (u := u)
    (Eventually.of_forall fun i _ hz => (f.qHol i _ hz).sub (f.hol _ hz))
    (fun w hw => by
      obtain ⟨z,hz,ht⟩ := compact_limit (isCompact_sphere 0 R) hw
      exact f.q_converge hw hz ht) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h] with i hi
  intro z hz hn
  have he := norm_add_le ((P i).Q z-Z z) (Z z-1)
  rw [sub_add_sub_cancel,show (P i).Q z = -1 by linear_combination hn,
    show (-1:ℂ)-1 = -2 by norm_num,norm_neg,norm_ofNat] at he
  have hv := hi z hz
  rw [show (P i).Q z = -1 by linear_combination hn] at hv
  linarith [f.close hz]

lemma correctionHol :
    AnalyticOnNhd ℂ (correction (dslope (planar Z) 0)) (closedBall 0 R) :=
  fun _ hz => correction_holo ((f.planarHol _ hz).dslope 0) (f.planarLow hz)

lemma port_step {w : ι → ℂ} (hw : ∀ᶠ i in (u : Filter ι), w i ∈ sphere 0 R) :
    Tendsto (fun i => (planar (P i).Q (w i)-planar Z (w i))/((P i).d:ℂ)^2 -
      correction (dslope (planar Z) 0) (w i)) u (𝓝 0) := by
  obtain ⟨z,hz,ht⟩ := compact_limit (isCompact_sphere 0 R) hw
  have hc := sphere_subset_closedBall hz
  have hpn := f.plus hc
  have hn : z ≠ 0 := by
    rw [mem_sphere,dist_zero_right] at hz
    exact norm_pos_iff.mp (f.hr.trans_eq hz.symm)
  have hd : planar Z z ≠ 0 := by
    have h := slope_difference_zero (planar Z) z
    rw [f.planarZero,sub_zero] at h
    exact h ▸ mul_ne_zero hn (f.planarLow hc)
  have he := correction_at f.planarZero (f.planarHol z hc) hn hd
  have hzh := f.hol z hc
  have hcht := hzh.continuousAt.tendsto.comp ht
  have hq : Tendsto (fun i => (P i).Q (w i)) u (𝓝 (Z z)) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      (f.q_converge hw hz ht).add hcht
  have hh := ((f.chart_step hw hz ht).const_mul (-2*I)).div
    ((hq.const_add 1).mul (hcht.const_add 1)) (mul_ne_zero hpn hpn)
  have hh' := hh.sub ((f.correctionHol _ hc).continuousAt.tendsto.comp ht)
  have heq : -2*I*(-(1+z^2)/(z+z)*deriv Z z +
      Z z*((deriv (planar Z) 0)^2*((1+Z z)/(1-Z z)))) / ((1+Z z)*(1+Z z)) -
      correction (dslope (planar Z) 0) z = 0 := by
    have hs := port_speed hpn (f.apart hc hn)
    have ha : deriv (planar Z) z = -2*I/(1+Z z)^2*deriv Z z :=
      ((port_deriv hpn).comp z hzh.differentiableAt.hasDerivAt).deriv
    rw [he,ha,show planar Z z = port (Z z) from rfl,← two_mul z,← pow_two]
    linear_combination (deriv (planar Z) 0)^2 * hs
  rw [heq] at hh'
  apply hh'.congr'
  filter_upwards [hw,f.q_plus] with i hi hi'
  have hm := sphere_subset_closedBall hi
  simp only [Function.comp_def,Pi.div_apply,planar]
  rw [port_sub (hi' _ hm) (f.plus hm)]
  ring

theorem variation :
    Variation (u : Filter ι) (fun i => ((P i).d:ℂ)) 0 (planar Z)
      (fun i => planar (P i).Q) (correction (dslope (planar Z) 0)) := by
  apply variation_circle f.hr f.planarHol _ f.correctionHol fun _ hw => f.port_step hw
  filter_upwards [f.q_plus] with i hi
  intro z hz
  have hd := f.qHol i z hz
  unfold planar Function.comp port
  fun_prop (disch := exact hi z hz)

end ChartFamily

variable {ι : Type} {s : Scale ι ℂ} {v : ι → ℂ} {k : ℂ}

lemma driver_expansions {D : ℂ → ℂ} {E : ι → ℂ → ℂ}
    (h : Variation s.l s.d 0 D E (correction (dslope D 0)))
    (hd : AnalyticAt ℂ D 0) (h0 : D 0 = 0) (ha : deriv D 0 ≠ 0)
    (hv : Expansion s v 0 k 0) (hk : k^2 = 2/3) :
    let a := deriv D 0
    let b := deriv (dslope D 0) 0
    Expansion s (fun i => E i (v i)) 0 (a*k) (-5*b/6) ∧
    Expansion s (fun i => deriv (E i) (v i)) a (2*b*k)
      ((a^3-a)/2+b^2/(2*a)) := by
  dsimp only
  obtain ⟨h1,h2⟩ := variation_expansion h hv hd
  have hn : dslope D 0 0 ≠ 0 := by rwa [dslope_same]
  rw [h0,second_coefficient hd,correction_zero hn,hk] at h1
  rw [third_factor h0 hd,second_coefficient hd,correction_deriv (hd.dslope 0) hn,
    dslope_same,hk] at h2
  exact ⟨h1.coeff rfl rfl (by ring),h2.coeff rfl rfl (by ring)⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Angular Jacobians in real and complex coordinates. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι : Type} {s : Scale ι ℝ}

lemma Expansion.im {f : ι → ℂ} {a b c : ℂ} (h : Expansion s.complex f a b c) :
    Expansion s (fun i => (f i).im) a.im b.im c.im := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,Complex.continuous_im.continuousAt.tendsto.comp hu,?_⟩
  filter_upwards [he] with i hi
  simp only [hi,Complex.add_im,Scale.complex,← Complex.ofReal_pow,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Function.comp_apply]

lemma Expansion.log_norm {f : ι → ℂ} {a b : ℝ} {c : ℂ}
    (h : Expansion s.complex f a b c) (ha : 0 < a) :
    Expansion s (fun i => Real.log ‖f i‖) (Real.log a) (b/a) (c.re/a-(b/a)^2/2) := by
  have ht := h.re.sq.add h.im.sq
  simp only [ofReal_re,ofReal_im,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero] at ht
  have hh := (ht.log (sq_pos_of_pos ha)).div_const 2
  apply Expansion.congr (hh.coeff ?_ ?_ ?_)
  · apply Eventually.of_forall
    intro i
    change Real.log ((f i).re^2+(f i).im^2)/2 = Real.log ‖f i‖
    rw [show (f i).re^2+(f i).im^2 = ‖f i‖^2 by rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two],Real.log_pow]
    norm_num
  · rw [Real.log_pow]; norm_num
  · field_simp
  · field_simp; ring

lemma Expansion.log_norm_one {f : ι → ℂ} {c : ℂ} (h : Expansion s.complex f 1 0 c) :
    Expansion s (fun i => Real.log ‖f i‖) 0 0 c.re := by
  have he : Expansion s.complex f ((1:ℝ):ℂ) ((0:ℝ):ℂ) c := by simpa using h
  simpa using he.log_norm zero_lt_one

def angularLog (D : ℂ → ℂ) (t : ℝ) :=
  Real.log ‖deriv D (t:ℂ)‖ + Real.log (1+t^2) - Real.log (1+(D (t:ℂ)).re^2)

lemma driver_motion {D : ℂ → ℂ} {E : ι → ℂ → ℂ} {v : ι → ℝ} {k a w : ℝ}
    (h : Variation s.l s.complex.d 0 D E (correction (dslope D 0)))
    (hd : AnalyticAt ℂ D 0) (h0 : D 0 = 0) (ha : 0 < a)
    (h1 : deriv D 0 = (a:ℂ)) (h2 : deriv (dslope D 0) 0 = (a:ℂ)*w)
    (hv : Expansion s v 0 k 0) (hk : k^2 = 2/3) :
    Jump s a k w (fun i => (E i (v i:ℂ)).re) ∧
      Expansion s (fun i => angularLog (E i) (v i)) (Real.log a)
        (2*k*w) ((1-a^2-5*w^2)/6) := by
  have ha' := ofReal_ne_zero.mpr ha.ne'
  have hv' := hv.ofReal
  rw [ofReal_zero] at hv'
  have hk' : (k:ℂ)^2 = 2/3 := by simpa using congrArg (fun x : ℝ => (x:ℂ)) hk
  obtain ⟨hv1,hv2⟩ := driver_expansions (s := s.complex) h hd h0 (h1.trans_ne ha') hv' hk'
  rw [h1,h2] at hv1 hv2
  have he : Expansion s (fun i => (E i (v i:ℂ)).re) 0 (a*k) (-5*a*w/6) := by
    have hz : Expansion s.complex (fun i => E i (v i:ℂ)) (0:ℂ) ((a*k:ℝ):ℂ)
        ((-5*a*w/6:ℝ):ℂ) := by
      push_cast
      exact hv1.coeff rfl rfl (by ring)
    simpa using hz.re
  have hm : Expansion s.complex (fun i => deriv (E i) (v i:ℂ)) (a:ℂ)
      ((2*a*w*k:ℝ):ℂ) (((a^3-a)/2+a*w^2/2:ℝ):ℂ) := by
    push_cast
    exact hv2.coeff rfl (by ring) (by field_simp)
  have hl := hm.log_norm ha
  rw [ofReal_re] at hl
  have ht := (hl.add ((hv.sq.const_add 1).log (charge_positive 0))).sub
    ((he.sq.const_add 1).log (charge_positive 0))
  refine ⟨he,ht.coeff (by ring) ?_ ?_⟩
  · field_simp; ring
  simp only [mul_zero,zero_mul,zero_add,zero_div]
  field_simp
  ring_nf
  rw [hk]
  ring

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Transport of marks distinct from the driver by a small normalized hull. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def field (a : ℝ) (z : ℂ) := z*((a:ℂ)*((1+z)/(1-z)))

lemma field_analytic (a : ℝ) {z : ℂ} (hz : z ≠ 1) : AnalyticAt ℂ (field a) z := by
  unfold field
  fun_prop (disch := exact sub_ne_zero.mpr (Ne.symm hz))

lemma field_deriv (a x : ℝ) : (deriv (field a) (point x)).re = -a*(1+x^2)/2 := by
  have hn := sub_ne_zero.mpr (Ne.symm (point_ne x))
  have hi := hasDerivAt_id' (point x)
  have hd := hi.mul (((hi.const_add 1).div (hi.const_sub 1) hn).const_mul (a:ℂ))
  have he : I*((1+point x)/(1-point x)) = (x:ℂ) := by
    simpa [port,sub_eq_add_neg] using point_port x
  have h1 : 4*point x/(1-point x)^2 = -(1+(x:ℂ)^2) := by
    conv_rhs => rw [← he,mul_pow,Complex.I_sq]
    field_simp
    ring
  have h2 : deriv (field a) (point x) =
      (a:ℂ)*((1+point x)/(1-point x)+4*point x/(1-point x)^2/2) := by
    apply hd.deriv.trans
    simp only [Pi.div_apply]
    field_simp
    ring
  have h3 : (1+point x)/(1-point x) = -I*x := by
    rw [← he,← mul_assoc,neg_mul,← pow_two,Complex.I_sq,neg_neg,one_mul]
  rw [h2,h1,h3]
  simp only [← ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,add_re,
    neg_re,I_re,neg_zero,div_ofNat_re,one_re]
  ring

variable {ι : Type} {u : Ultrafilter ι} {h : ι → ℝ} {C a : ℝ} {A : ∀ i, Hull (C*h i)}

structure Speed (A : ∀ i, Hull (C*h i)) (u : Ultrafilter ι) (a : ℝ) : Prop where
  small : Tendsto h u (𝓝 0)
  pos : ∀ i, 0 < h i
  apos : 0 < a
  limit : Tendsto (fun i => (A i).tau/(h i)^2) u (𝓝 (a^2))

def stepScale (u : Ultrafilter ι) (h : ι → ℝ) (ht : Tendsto h u (𝓝 0)) (hp : ∀ i, 0 < h i) :
    Scale ι ℝ := ⟨u,h,ht,Eventually.of_forall fun i => (hp i).ne'⟩

namespace Speed
variable (s : Speed A u a)
include s

lemma tau_pos : ∀ᶠ i in (u : Filter ι), 0 < (A i).tau := by
  filter_upwards [s.limit.eventually (lt_mem_nhds (sq_pos_of_pos s.apos))] with i hi
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos (s.pos i))).mp hi

lemma transport (x : ℝ) :
    Carried (stepScale u h s.small s.pos) a x (fun i => coord ((A i).reflected (point x))) := by
  have ht := (shift_point (A := A) s.small (Eventually.of_forall s.pos) s.limit
    (sq_pos_of_pos s.apos) (tendsto_const_nhds (x := x))).2
  apply Expansion.quadratic
  apply (s.limit.mul ht).congr'
  filter_upwards [s.tau_pos] with i hi
  change (A i).tau / (h i)^2 * (_ / (A i).tau) = _ / (h i)^2
  rw [div_mul_div_comm,mul_comm (A i).tau, mul_div_mul_right _ _ hi.ne']

lemma variation (z : ℂ) (hz : z ≠ 1) :
    Variation (u : Filter ι) (fun i => (h i:ℂ)) z id (fun i => (A i).reflected) (field (a^2)) := by
  let R := ‖z-1‖/3
  have hr : 0 < R := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (by norm_num)
  have hfar : ∀ w ∈ closedBall z R, R < ‖w-1‖ := by
    intro w hw
    have he : ‖z-1‖ = 3*R := by unfold R; ring
    rw [mem_closedBall,dist_eq_norm_sub] at hw
    have hh := norm_sub_le_norm_sub_add_norm_sub z w 1
    rw [norm_sub_rev z w] at hh
    linarith
  have hn : ∀ w ∈ closedBall z R, w ≠ 1 :=
    fun _ hw => sub_ne_zero.mp (norm_pos_iff.mp (hr.trans (hfar _ hw)))
  have ha : AnalyticOnNhd ℂ (field (a^2)) (closedBall z R) := fun _ hw => field_analytic _ (hn _ hw)
  have hh : ∀ᶠ i in (u : Filter ι), C*h i < R := by
    exact (s.small.const_mul C).eventually (gt_mem_nhds (by rwa [mul_zero] : C*0 < R))
  have hb : ∀ᶠ i in (u : Filter ι), AnalyticOnNhd ℂ (A i).reflected (closedBall z R) := by
    filter_upwards [hh] with i hi
    intro w hw
    exact (A i).refl_holo.analyticAt ((isOpen_lt continuous_const
      (continuous_id.sub continuous_const).norm).mem_nhds (hi.trans (hfar w hw)))
  apply variation_circle hr (fun _ _ => analyticAt_id) hb ha
  intro w hw
  obtain ⟨v,hv,ht⟩ := compact_limit (isCompact_sphere _ _) hw
  have ht' : Tendsto (fun i => ((A i).tau:ℂ)/(h i:ℂ)^2) u (𝓝 ((a^2:ℝ):ℂ)) := by
    simpa only [ofReal_div,ofReal_pow] using s.limit.ofReal
  have he := refl_exp_limit (A := A) s.small (Eventually.of_forall s.pos) ht
    (hn v (sphere_subset_closedBall hv)) ht'
  have he' := he.sub ((ha v (sphere_subset_closedBall hv)).continuousAt.tendsto.comp ht)
  change Tendsto _ _ (𝓝 (field (a^2) v - field (a^2) v)) at he'
  rwa [sub_self] at he'

lemma logDerivative (x : ℝ) :
    Expansion (stepScale u h s.small s.pos)
      (fun i => Real.log ‖deriv (A i).reflected (point x)‖) 0 0 (-(a^2)*(1+x^2)/2) := by
  have hd := (s.variation _ (point_ne x)).derivative _ tendsto_const_nhds
  rw [deriv_id] at hd
  have he : Expansion (stepScale u h s.small s.pos).complex
      (fun i => deriv (A i).reflected (point x)) 1 0 (deriv (field (a^2)) (point x)) :=
    Expansion.quadratic hd
  exact he.log_norm_one.coeff rfl rfl (field_deriv _ _)

end Speed
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Transport of an interval enclosing all obstructed boundary points. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

namespace Height
variable (s : Height)

lemma inv_deriv : deriv s.slit.inn 0 = (((1-s.d^2)⁻¹:ℝ):ℂ) := by
  have hn := sub_pos.mpr s.sq_lt
  have h0 : 0 ∈ s.slit.U := by rw [← s.pole_out]; exact s.slit.outTo zero_disk
  have he : s.slit.inn ∘ s.slit.out =ᶠ[𝓝 0] id :=
    Eventually.mono (open_disk.mem_nhds zero_disk) fun _ hi => s.slit.left _ hi
  have hh := he.deriv_eq
  rw [deriv_comp 0 (s.slit.in_diff (s.slit.outTo zero_disk)) (s.slit.out_diff zero_disk),
    s.pole_out,s.pole_deriv,deriv_id,ofReal_sub,ofReal_one,ofReal_pow] at hh
  rw [ofReal_inv,ofReal_sub,ofReal_one,ofReal_pow]
  exact eq_inv_of_mul_eq_one_left hh

def outer (hs : 4*s.d < 1/2) : Hull (4*s.d) where
  toAtlas := s.slit
  pos := mul_pos (by norm_num) s.pos
  small := hs
  center := s.pole_out
  scale := (1-s.d^2)⁻¹
  scale_pos := inv_pos.mpr (sub_pos.mpr s.sq_lt)
  normalized := s.inv_deriv
  covers := by
    intro z hz hf
    refine ⟨hz,port_maps hz,?_⟩
    by_contra! hn
    have ht : port z = ((port z).im:ℂ)*I := by
      apply Complex.ext <;> simp [hn.1]
    have hp : 0 < (port z).im := port_maps hz
    have hb := cay_dist (port_maps hz).le
    rw [cay_port (port_ne hz),dist_eq_norm_sub] at hb
    have he : ‖port z‖ = (port z).im := by
      calc
        _ = ‖((port z).im:ℂ)*I‖ := congrArg norm ht
        _ = _ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_I,mul_one]
    linarith [hn.2]

end Height

variable {ι : Type} {u : Ultrafilter ι} {s : ι → Height}

lemma outer_speed (hs : ∀ i, 4*(s i).d < 1/2) (hh : Tendsto (fun i => (s i).d) u (𝓝 0)) :
    Speed (C := 4) (h := fun i => (s i).d) (fun i => (s i).outer (hs i)) u 1 := by
  refine ⟨hh,fun i => (s i).pos,zero_lt_one,?_⟩
  have ht := ((hh.pow 2).const_sub 1).inv₀ (by norm_num)
  norm_num at ht
  rw [one_pow]
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  change (1-(s i).d^2)⁻¹ = ((1-(s i).d^2)⁻¹-1)/(s i).d^2
  have hp := (s i).pos
  have hm := sub_pos.mpr (s i).sq_lt
  field_simp
  ring

lemma diagonal_slack {δ : ι → ℝ} (hd : Tendsto δ u (𝓝 0)) (hp : ∀ i, 0 < δ i)
    (S : ι → Set ℝ) (hs : ∀ i, ∀ x ∈ S i, 0 ≤ x)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι), ε ∈ S i) :
    ∃ e : ι → ℝ, Tendsto e u (𝓝 0) ∧ ∀ᶠ i in (u : Filter ι), e i ∈ S i := by
  classical
  have hb : ∀ i, BddBelow (S i) := fun i => ⟨0,hs i⟩
  have hx : ∀ i, ∃ x : ℝ, (S i).Nonempty → x ∈ S i ∧ x < sInf (S i) + δ i := by
    intro i
    by_cases h : (S i).Nonempty
    · obtain ⟨x,hx,ht⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right _ (hp i))
      exact ⟨x,fun _ => ⟨hx,ht⟩⟩
    exact ⟨0,fun hi => (h hi).elim⟩
  choose e he' using hx
  have hh : ∀ᶠ i in (u : Filter ι), e i ∈ S i := (he 1 one_pos).mono fun i hi =>
    (he' i ⟨1,hi⟩).1
  refine ⟨e,?_,hh⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he (ε/2) (half_pos hε),hd.eventually (gt_mem_nhds (half_pos hε)),hh]
    with i hi hi' hi''
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hs i _ hi'')]
  linarith [(he' i ⟨_,hi⟩).2,csInf_le (hb i) hi]

namespace Speed
variable {h : ι → ℝ} {C a : ℝ} {H : ∀ i, Hull (C*h i)} (v : Speed H u a)
include v

lemma enclose {A : Atlas} (he : ∀ i, (H i).U = A.cutDomain (s i))
    {p q : ℝ} (hl : label A q (-p)) (hpq : p ≤ q) :
    let S := stepScale u h v.small v.pos
    ∃ P Q : ι → ℝ, Carried S a p P ∧ Carried S a q Q ∧
      ∀ᶠ i in (u : Filter ι), P i ≤ Q i ∧ label (A.after (H i) (he i)) (Q i) (-P i) := by
  let K := max |q| |-p|
  let S (i : ι) := {ε : ℝ | 0 ≤ ε ∧ label (A.after (H i) (he i))
      (q+(drag q+ε)*(H i).tau) (-p+(drag (-p)+ε)*(H i).tau)}
  have hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (u : Filter ι), ε ∈ S i := by
    intro ε hε
    have hb := update_labels (B := fun _ => A) (c := fun _ => q) (d := fun _ => -p) he
      (fun _ => hl) (fun _ => le_max_left _ _) (fun _ => le_max_right _ _) v.small
      (Eventually.of_forall v.pos) v.limit (sq_pos_of_pos v.apos) hε
    exact hb.mono fun _ hi => ⟨hε.le,hi⟩
  obtain ⟨e,het,he'⟩ := diagonal_slack v.small v.pos S (fun _ _ h' => h'.1) hs
  intro scale
  refine ⟨fun i => p+(drag p-e i)*(H i).tau,fun i => q+(drag q+e i)*(H i).tau,?_,?_,?_⟩
  · apply Expansion.quadratic
    have ht := v.limit.mul (het.const_sub (drag p))
    rw [sub_zero] at ht
    exact ht.congr' (Eventually.of_forall fun i => by change _ = (p+_-p)/h i^2; ring)
  · apply Expansion.quadratic
    have ht := v.limit.mul (het.const_add (drag q))
    rw [add_zero] at ht
    exact ht.congr' (Eventually.of_forall fun i => by change _ = (q+_-q)/h i^2; ring)
  have ht : Tendsto (fun i => (H i).tau) u (𝓝 0) := by
    have hh := v.limit.mul (v.small.pow 2)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero 2 (v.pos i).ne'))
  have hsmall : ∀ᶠ i in (u : Filter ι), (H i).tau*(1+3*K^2) < 1 :=
    (ht.mul_const _).eventually (gt_mem_nhds (by rw [zero_mul]; norm_num))
  filter_upwards [he',v.tau_pos,hsmall] with i hi hpos hlt
  constructor
  · have ht' := drag_mono (K := K) hpos hlt (by unfold K; rw [abs_neg]; exact le_max_right _ _)
      (le_max_left _ _) hpq
    linarith [mul_nonneg hi.1 hpos.le]
  · have hh := hi.2
    rwa [show -(p+(drag p-e i)*(H i).tau) = -p+(drag (-p)+e i)*(H i).tau by unfold drag; ring]

end Speed
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Full infinitesimal update of the marked configuration. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

structure Proper (m : Marks) : Prop where
  R : 0 < m.R
  a : 0 < m.a
  b : 0 < m.b
  g : 0 < m.g
  vy : m.v < m.y
  yp : m.y < m.p
  pq : m.p ≤ m.q

def passive (H G : Atlas) (x y v : ℝ) :=
  Real.exp (Real.log v + Real.log ‖deriv H.reflected (point x)‖ -
    Real.log ‖deriv G.reflected (point y)‖)

def move {r t : ℝ} (m : Marks) (Y V : ℝ) (H : Hull r) (G : Hull t)
    (E : ℂ → ℂ) (p q d k : ℝ) : Marks :=
  let e := (E ((k*d:ℝ):ℂ)).re
  ⟨m.R*H.scale/G.scale,Real.exp (angularLog E (k*d)),
    passive H.toAtlas G.toAtlas m.y Y m.b,passive H.toAtlas G.toAtlas m.v V m.g,
    tilt e (coord (H.reflected (point m.y))),tilt e (coord (H.reflected (point m.v))),
    tilt e p,tilt e q⟩

variable {ι : Type} {u : Ultrafilter ι} {h : ι → ℝ} {C a B : ℝ}
    {H : ∀ i, Hull (C*h i)} {G : ∀ i, Hull (B*h i)}
namespace Speed

lemma scale_log (v : Speed H u a) :
    Expansion (stepScale u h v.small v.pos) (fun i => Real.log (H i).scale) 0 0 (a^2) := by
  have h0 : Expansion (stepScale u h v.small v.pos) (fun i => (H i).scale) 1 0 (a^2) :=
    Expansion.quadratic v.limit
  simpa using h0.log zero_lt_one

lemma radius (v : Speed H u a) (w : Speed G u 1) {R : ℝ} (hr : 0 < R) :
    Expansion (stepScale u h v.small v.pos) (fun i => Real.log (R*(H i).scale/(G i).scale))
      (Real.log R) 0 (a^2-1) := by
  have hh := (v.scale_log.const_add (Real.log R)).sub w.scale_log
  apply Expansion.congr (hh.coeff (by ring) (by ring) (by ring))
  apply Eventually.of_forall
  intro i
  change Real.log R + Real.log (H i).scale - Real.log (G i).scale = Real.log (R*(H i).scale/(G i).scale)
  exact (by rw [Real.log_div (mul_pos hr (H i).scale_pos).ne' (G i).scale_pos.ne',
    Real.log_mul hr.ne' (H i).scale_pos.ne'])

lemma along (v : Speed H u a) (w : Speed G u 1) (x y b : ℝ) :
    Expansion (stepScale u h v.small v.pos)
      (fun i => Real.log (passive (H i).toAtlas (G i).toAtlas x y b))
      (Real.log b) 0 (passiveDrift a x y) := by
  have he := ((v.logDerivative x).const_add (Real.log b)).sub (w.logDerivative y)
  apply Expansion.congr (he.coeff (by ring) (by ring) (by unfold passiveDrift; ring))
  exact Eventually.of_forall fun _ => (Real.log_exp _).symm

end Speed

lemma ChartFamily.speed {R b : ℝ} {P : ι → TwoCharts R 2 b C} {Z : ℂ → ℂ}
    (f : ChartFamily P u Z) (ha : 0 < a) (h1 : deriv (planar Z) 0 = (a:ℂ)) :
    Speed (C := C) (h := fun i => (P i).d) (fun i => (P i).A) u a := by
  refine ⟨f.shrink,fun i => (P i).pos,ha,?_⟩
  have he := f.rate
  rw [h1,← ofReal_pow] at he
  simpa only [Function.comp_def,← ofReal_pow,div_ofReal_re,ofReal_re] using
    continuous_re.continuousAt.tendsto.comp he

theorem updated {m : Marks} (hm : Proper m) (vh : Speed H u m.a) (vg : Speed G u 1)
    {E : ι → ℂ → ℂ} {D : ℂ → ℂ}
    (hv : Variation (u : Filter ι) (fun i => (h i:ℂ)) 0 D E (correction (dslope D 0)))
    (hd : AnalyticAt ℂ D 0) (h0 : D 0 = 0) {w : ℝ}
    (h1 : deriv D 0 = (m.a:ℂ)) (h2 : deriv (dslope D 0) 0 = (m.a:ℂ)*w)
    {p q : ι → ℝ} (hp : Carried (stepScale u h vh.small vh.pos) m.a m.p p)
    (hq : Carried (stepScale u h vh.small vh.pos) m.a m.q q)
    (Y V : ℝ) {k : ℝ} (hk : k^2 = 2/3) :
    Motion (stepScale u h vh.small vh.pos) m
      (fun i => move m Y V (H i) (G i) (E i) (p i) (q i) (h i) k) w k Y V := by
  let s := stepScale u h vh.small vh.pos
  have hx : Expansion s (fun i => k*h i) 0 k 0 := by
    exact ((Expansion.step s).const_mul k).coeff (mul_zero _) (mul_one _) (mul_zero _)
  obtain ⟨he,ha⟩ := driver_motion (s := s) hv hd h0 hm.a h1 h2 hx hk
  have hy := vh.transport m.y
  have hu := vh.transport m.v
  exact ⟨hk,vh.radius vg hm.R,ha.congr (Eventually.of_forall fun _ => (Real.log_exp _).symm),
    vh.along vg m.y Y m.b,vh.along vg m.v V m.g,hy.jump_left he hk,hu.jump_left he hk,
    hp.jump_left he hk,hq.jump_left he hk,hu.jump_pair hy he hm.vy,hy.jump_pair hp he hm.yp,
    hy.jump_pair hq he (hm.yp.trans_le hm.pq)⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Centered conformal maps and reflection at their free arcs. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

namespace Atlas
variable (A : Atlas)

def Centered := A.out 0 = 0
def innerRadius := ‖deriv A.inn 0‖

variable {A}
namespace Centered
variable (h : A.Centered)
include h

lemma zero : 0 ∈ A.U := (show A.out 0 = 0 from h) ▸ A.outTo zero_disk

lemma atZero : A.inn 0 = 0 := by simpa only [show A.out 0 = 0 from h] using A.left 0 zero_disk

lemma inverse : ‖deriv A.out 0‖ * A.innerRadius = 1 := by
  simpa only [innerRadius,h.atZero] using A.deriv_inv h.zero

lemma norm_le {z : ℂ} (hz : z ∈ disk) : ‖A.out z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball A.dOut
    (fun _ hw => ball_subset_closedBall (A.sub (A.outTo hw))) h (in_disk.mp hz)

lemma deriv_le : ‖deriv A.out 0‖ ≤ 1 := by
  refine norm_deriv_le_one_of_mapsTo_ball A.dOut ?_ one_pos
  rw [show A.out 0 = 0 from h]
  exact fun _ hw => ball_subset_closedBall (A.sub (A.outTo hw))

lemma rad_ge : 1 ≤ A.innerRadius := by
  have hh := mul_le_mul_of_nonneg_right h.deriv_le (norm_nonneg (deriv A.inn 0))
  change ‖deriv A.out 0‖ * A.innerRadius ≤ 1 * A.innerRadius at hh
  rwa [h.inverse,one_mul] at hh

lemma lower {a : ℝ} (_ha : 0 < a) (hs : 4*a ≤ ‖deriv A.out 0‖) :
    ball (0:ℂ) a ⊆ A.U := by
  have he := koebe_quarter_ball_subset A.dOut A.out_inj zero_disk
  rw [show A.out 0 = 0 from h,norm_zero] at he
  exact (ball_subset_ball (by linarith)).trans (he.trans A.outTo.image_subset)

lemma divided {a : ℝ} (ha : 0 < a) (hs : 4*a ≤ ‖deriv A.out 0‖)
    {z : ℂ} (hz : z ∈ disk) : a ≤ ‖dslope A.out 0 z‖ := by
  by_cases he : z = 0
  · rw [he,dslope_same]
    linarith
  have h0 : A.out 0 = 0 := h
  have h1 := slope_difference_zero A.out z
  rw [h0,sub_zero] at h1
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  rw [← norm_mul,h1]
  by_cases hx : ‖A.out z‖ < a
  · have hb := h.lower ha hs
    have hm : MapsTo A.inn (ball 0 a) (closedBall (A.inn 0) 1) := by
      rw [h.atZero]
      exact fun _ hw => ball_subset_closedBall (A.inTo (hb hw))
    have hh := dist_le_div_mul_dist_of_mapsTo_ball (A.dIn.mono hb) hm
      (mem_ball_zero_iff.mpr hx)
    rw [h.atZero,A.left _ hz,dist_zero_right,dist_zero_right,one_div,inv_mul_eq_div] at hh
    exact (le_div_iff₀ ha).mp hh
  exact (mul_le_of_le_one_left ha.le (in_disk.mp hz).le).trans (not_lt.mp hx)

lemma away {a : ℝ} (ha : 0 < a) (hs : 4*a ≤ ‖deriv A.out 0‖)
    {z : ℂ} (hz : z ∈ disk) : ‖z‖*a ≤ ‖A.out z‖ := by
  have he := mul_le_mul_of_nonneg_left (h.divided ha hs hz) (norm_nonneg z)
  rwa [← norm_mul,slope_difference_zero,show A.out 0 = 0 from h,sub_zero] at he

lemma free_quotient {z : ℂ} (hz : z ∈ circ) (hf : Free A.out z) :
    Free (dslope A.out 0) z := by
  have hn := on_circ.mp hz
  have hne := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have ht := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := disk) (a := z))).norm
  rw [hn] at ht
  have hh := Tendsto.div hf ht one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds hne)] with w hw
  rw [dslope_of_ne _ hw,slope_def_field,show A.out 0 = 0 from h,sub_zero,sub_zero,norm_div]
  rfl

lemma out_bound {x : ℂ} {s a R : ℝ} (hx : x ∈ circ) (hs : 0 < s) (ha : 0 < a)
    (hr : s+s/a < R) (hr' : R < 1) (hl : 4*a ≤ ‖deriv A.out 0‖)
    (hf : ∀ y ∈ circ, dist y x < 4*R → Free A.out y)
    {z : ℂ} (hz : z ∈ disk) (hz' : z ∈ ball x R) : ‖deriv A.out z‖ ≤ 2*(1+1/s) := by
  have hne : z ≠ 0 := by
    intro he
    rw [he,mem_ball,dist_zero_left,on_circ.mp hx] at hz'
    exact (not_lt.mpr hr'.le) hz'
  have hd := (differentiableOn_dslope (open_disk.mem_nhds zero_disk)).mpr A.dOut
  have hh := peak_defect hx hs ha hr hd (fun _ hw => h.divided ha hl hw)
    (fun _ hy hd' => h.free_quotient hy (hf _ hy hd')) hz hz' hne
  have hx' := mul_le_mul_of_nonneg_left hh (norm_nonneg z)
  have he : ‖z‖ * ‖dslope A.out 0 z‖ = ‖A.out z‖ := by
    rw [← norm_mul,slope_difference_zero,show A.out 0 = 0 from h,sub_zero]
  have hn := sub_pos.mpr (in_disk.mp hz)
  have hl' := mul_le_of_le_one_left (div_nonneg hn.le hs.le) (in_disk.mp hz).le
  apply le_of_mul_le_mul_left _ hn
  apply (disk_deriv A.dOut (fun _ hw => A.sub (A.outTo hw)) hz).trans
  simp only [div_eq_mul_inv] at hx' hl' ⊢
  nlinarith [sq_nonneg (1-‖A.out z‖)]

end Centered
end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Uniform extension of a centered conformal map through a circular arc. -/

open Set Filter Metric Complex
open scoped Topology ComplexConjugate NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

namespace Atlas.Centered
variable {A : Atlas} (hc : A.Centered)
include hc

lemma extension {x : ℂ} (hx : x ∈ circ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hR' : R < 1)
    (hn : 4*a ≤ ‖deriv A.out 0‖) (hf : ∀ y ∈ circ, dist y x < 4*R → Free A.out y) :
    ∃ g : ℂ → ℂ, Continuous g ∧ EqOn (extendFrom disk A.out) g (ball x R ∩ closure disk)
      ∧ ∀ y ∈ ball x R ∩ circ, ‖g y‖ = 1 := by
  let s := (R/2)/(1+1/a)
  have hs : 0 < s := by unfold s; positivity
  have hr : s+s/a < R := by
    rw [show s+s/a = R/2 by unfold s; field_simp]
    linarith
  have hdf := fun w (hw : w ∈ disk) => A.dOut.differentiableAt (open_disk.mem_nhds hw)
  have hl : LipschitzOnWith ⟨2*(1+1/s),by positivity⟩ A.out (ball x R ∩ disk) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ hw => hdf _ hw.2)
      (fun _ hw => hc.out_bound hx hs ha hr hR' hn hf hw.2 hw.1)
      ((convex_ball x R).inter (convex_ball _ _))
  obtain ⟨g,hg,he⟩ := hl.extend_finite_dimension
  have ht (y : ℂ) (hy : y ∈ ball x R) : Tendsto A.out (𝓝[disk] y) (𝓝 (g y)) := by
    apply (hg.continuous.continuousAt.continuousWithinAt (s := disk)).tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy),self_mem_nhdsWithin]
      with w hw hw' using (he ⟨hw,hw'⟩).symm
  refine ⟨g,hg.continuous,fun y hy => extendFrom_eq hy.2 (ht y hy.1),?_⟩
  intro y hy
  have := circ_nb hy.2
  exact tendsto_nhds_unique (ht _ hy.1).norm (hf y hy.2 (by linarith [mem_ball.mp hy.1]))

lemma arc_holo {x : ℂ} (_hx : x ∈ circ) {a R : ℝ} (ha : 0 < a) (hn : 4*a ≤ ‖deriv A.out 0‖) (hR : 0 < R)
    (hR' : R < 1) (hf : ∀ y ∈ circ, dist y x < 8*R → Free A.out y) :
    DifferentiableOn ℂ A.full (ball x R) ∧
      ∀ z ∈ ball x R, (‖A.full z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.full z‖ = 1 ↔ ‖z‖ = 1) := by
  suffices h : ∀ z ∈ ball x R, DifferentiableAt ℂ A.full z ∧
      (‖A.full z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.full z‖ = 1 ↔ ‖z‖ = 1) from
    ⟨fun z hz => (h z hz).1.differentiableWithinAt,fun z hz => (h z hz).2⟩
  intro z hz
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have hu := in_disk.mpr h
    have hh : ‖A.full z‖ < 1 := by rw [A.full_in hu]; exact in_disk.mp (A.sub (A.outTo hu))
    refine ⟨(A.out_diff hu).congr_of_eventuallyEq ?_,iff_of_true hh h,iff_of_false hh.ne h.ne⟩
    filter_upwards [open_disk.mem_nhds hu] with w hw using A.full_in hw
  · have hfree : ∀ y ∈ circ, dist y z < 4*R → Free A.out y := fun y hy hy' =>
      hf y hy (by linarith [mem_ball.mp hz,dist_triangle y z x])
    obtain ⟨g,hg,he,hm⟩ := hc.extension (on_circ.mpr h) ha hR hR' hn hfree
    have hext : EqOn (extendFrom disk A.out) A.out disk := extendFrom_extends A.dOut.continuousOn
    have hh : ‖A.full z‖ = 1 := by
      rw [full,doubled,ite_eq_left h.le,he ⟨mem_ball_self hR,circ_closure (on_circ.mpr h)⟩]
      exact hm z ⟨mem_ball_self hR,on_circ.mpr h⟩
    refine ⟨doubled_holo (on_circ.mpr h) hR hg he hm ?_ ?_,
      iff_of_false (not_lt.mpr hh.ge) (not_lt.mpr h.ge),iff_of_true hh h⟩
    · intro v hv
      apply (A.out_diff hv.2).congr_of_eventuallyEq
      filter_upwards [open_disk.mem_nhds hv.2] with w hw using hext hw
    · intro v hv
      rw [hext hv.2]
      intro he'
      have ht := A.out_inj hv.2 zero_disk (he'.trans (show A.out 0 = 0 from hc).symm)
      have hne := hv.1
      rw [ht,mem_ball,dist_zero_left,h] at hne
      exact (not_lt.mpr hR'.le) hne
  · have hm : rev z ∈ disk := in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h)
    have hp : 0 < ‖A.out (rev z)‖ := by
      apply lt_of_lt_of_le _ (hc.away ha hn hm)
      rw [norm_rev]; have hz' := zero_lt_one.trans h; positivity
    have hh : 1 < ‖A.full z‖ := by
      rw [A.full_out h,norm_rev,one_lt_inv₀ hp]
      exact in_disk.mp (A.sub (A.outTo hm))
    refine ⟨?_,iff_of_false (not_lt.mpr hh.le) (not_lt.mpr h.le),iff_of_false hh.ne' h.ne'⟩
    have hz' := norm_pos_iff.mp (zero_lt_one.trans h)
    have hd := (A.out_diff hm).comp (conj z)
      (differentiableAt_inv (by simpa using hz' : conj z ≠ 0) (𝕜 := ℂ))
    have dc := hd.conj_conj
    rw [starRingEnd_self_apply] at dc
    apply (dc.inv (by simpa [rev] using norm_pos_iff.mp hp)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)]
       with w hw using A.full_out hw

omit hc in
lemma arc_inj (A : Atlas) {x₀ : ℂ} {R : ℝ} (hd : DifferentiableOn ℂ A.full (ball x₀ R))
    (ht : ∀ z ∈ ball x₀ R, (‖A.full z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.full z‖ = 1 ↔ ‖z‖ = 1)) :
    InjOn A.full (ball x₀ R) := by
  have hop {x : ℂ} (hx : x ∈ ball x₀ R) (h : x ∈ circ) :
      𝓝 (A.full x) ≤ map A.full (𝓝 x) := by
    apply ((hd.analyticAt (isOpen_ball.mem_nhds hx)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    intro he
    obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp (circ_closure h) _ he
    have hu : A.full v = A.full x := hv
    rw [A.full_in hv'] at hu
    exact (in_disk.mp (A.sub (A.outTo hv'))).ne
      ((congrArg norm hu).trans ((ht x hx).2.mpr (on_circ.mp h)))
  intro x hx y hy he
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · have h1 := in_disk.mpr h
    have h2 := in_disk.mpr ((ht _ hy).1.mp (he ▸ (ht _ hx).1.mpr h))
    exact A.out_inj h1 h2 ((A.full_in h1).symm.trans (he.trans (A.full_in h2)))
  · have h1 := on_circ.mpr h
    have h2 := on_circ.mpr ((ht _ hy).2.mp (he ▸ (ht _ hx).2.mpr h))
    by_contra hne
    obtain ⟨s,t,hs,ht',hx',hy',hst⟩ := t2_separation hne
    have h3 : A.full '' (s ∩ ball x₀ R) ∈ 𝓝 (A.full x) :=
      hop hx h1 (image_mem_map (inter_mem (hs.mem_nhds hx') (isOpen_ball.mem_nhds hx)))
    have h4 : A.full '' (t ∩ ball x₀ R) ∈ 𝓝 (A.full y) :=
      hop hy h2 (image_mem_map (inter_mem (ht'.mem_nhds hy') (isOpen_ball.mem_nhds hy)))
    rw [he] at h3
    obtain ⟨z,⟨⟨v,hv,rfl⟩,⟨u,hu,he'⟩⟩,hz⟩ := mem_closure_iff_nhds.mp
      (circ_closure (on_circ.mpr ((ht y hy).2.mpr (on_circ.mp h2)))) _ (inter_mem h3 h4)
    have hv' := in_disk.mpr ((ht _ hv.2).1.mp (in_disk.mp hz))
    have hu' := in_disk.mpr ((ht _ hu.2).1.mp (by rw [he']; exact in_disk.mp hz))
    have huv := A.out_inj hu' hv' ((A.full_in hu').symm.trans (he'.trans (A.full_in hv')))
    exact disjoint_left.mp hst hv.1 (huv ▸ hu.1)
  · have h' : 1 < ‖y‖ := by
      rcases lt_trichotomy ‖y‖ 1 with h'|h'|h'
      · exact False.elim ((not_lt.mpr h.le) ((ht x hx).1.mp (by rw [he]; exact (ht _ hy).1.mpr h')))
      · exact False.elim (h.ne' ((ht x hx).2.mp (by rw [he]; exact (ht _ hy).2.mpr h')))
      exact h'
    rw [A.full_out h,A.full_out h'] at he
    have ht' := congrArg rev he
    rw [rev_rev,rev_rev] at ht'
    have hr := A.out_inj (in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h))
      (in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h')) ht'
    simpa only [rev_rev] using congrArg rev hr


lemma arc_bound {x : ℂ} (hx : x ∈ circ) {a R : ℝ} (ha : 0 < a)
    (hn : 4*a ≤ ‖deriv A.out 0‖) (hR : 0 < R) (hR' : R < 1)
    (hf : ∀ y ∈ circ, dist y x < 8*R → Free A.out y) :
    BoundedHol A.full x R (2/a) := by
  obtain ⟨hd,ht⟩ := hc.arc_holo hx ha hn hR hR' hf
  refine ⟨hd,?_⟩
  intro z hz
  rcases le_or_gt ‖z‖ 1 with h|h
  · apply le_trans _ ((one_le_div ha).mpr (by linarith [hc.deriv_le]))
    rcases h.eq_or_lt with h|h
    · exact ((ht z hz).2.mpr h).le
    exact ((ht z hz).1.mpr h).le
  have hl := in_disk.mpr (show ‖rev z‖ < 1 by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h)
  have hz' : ‖z‖ < 2 := by
    rw [mem_ball,dist_eq_norm_sub] at hz
    linarith [norm_sub_norm_le z x,on_circ.mp hx]
  have hr : 1/2 < ‖rev z‖ := by
    rw [norm_rev,one_div]
    exact (inv_lt_inv₀ (by norm_num) (zero_lt_one.trans h)).mpr hz'
  have hle : a/2 ≤ ‖A.out (rev z)‖ :=
    le_trans (by linarith [mul_le_mul_of_nonneg_right hr.le ha.le]) (hc.away ha hn hl)
  rw [A.full_out h,norm_rev,← inv_div]
  exact inv_anti₀ (half_pos ha) hle

end Atlas.Centered
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! A quantitative boundary form of the Schwarz lemma. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

lemma disk_decay {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f disk) (hf : MapsTo f disk disk)
    {z : ℂ} (hz : z ∈ disk) :
    (1-‖z‖)*(1-‖f 0‖)^2/2 ≤ 1-‖f z‖ := by
  let p := -f 0
  have hp : ‖p‖ < 1 := by
    rw [show p = -f 0 from rfl,norm_neg]; exact in_disk.mp (hf zero_disk)
  have ht := in_disk.mp (hf hz)
  have hm : DifferentiableOn ℂ (diskMobius p ∘ f) disk := by
    intro w hw
    exact ((diskMobius_hasDerivAt hp (in_disk.mp (hf hw))).differentiableAt.comp w
      (hd.differentiableAt (open_disk.mem_nhds hw))).differentiableWithinAt
  have hs := norm_le_norm_of_mapsTo_ball hm
    (fun w hw => ball_subset_closedBall (diskMobius_mem_ball hp (in_disk.mp (hf hw))))
    (by simp [diskMobius,p]) (in_disk.mp hz)
  have hg : 1-‖p‖ ≤ ‖1+conj p*f z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-(conj p*f z))
    rw [norm_one,norm_neg,norm_mul,norm_conj,sub_neg_eq_add] at h
    exact (sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg p) ht.le) _).trans h
  rw [Function.comp_apply,diskMobius,norm_div,div_le_iff₀ ((sub_pos.mpr hp).trans_le hg)] at hs
  have he : ‖1+conj p*f z‖^2-‖f z+p‖^2 = (1-‖p‖^2)*(1-‖f z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hx : (1-‖z‖)*(1-‖p‖)^2 ≤ 2*(1-‖f z‖) := by
    calc
      _ ≤ (1-‖z‖^2)*‖1+conj p*f z‖^2 :=
        mul_le_mul (by nlinarith [norm_nonneg z,in_disk.mp hz])
          (pow_le_pow_left₀ (sub_nonneg.mpr hp.le) hg 2) (sq_nonneg _)
            (by nlinarith [norm_nonneg z,in_disk.mp hz])
      _ ≤ ‖1+conj p*f z‖^2-‖f z+p‖^2 := by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2]
      _ = _ := he
      _ ≤ 1-‖f z‖^2 := mul_le_of_le_one_left
        (by nlinarith [norm_nonneg (f z)]) (sub_le_self _ (sq_nonneg _))
      _ ≤ _ := by nlinarith [sq_nonneg (1-‖f z‖)]
  rw [show p = -f 0 from rfl,norm_neg] at hx
  linarith

namespace Atlas.Centered
variable {A : Atlas} (h : A.Centered)
include h

lemma disk_bound : MapsTo A.out disk (closedBall (A.out 0) 1) := by
  rw [show A.out 0 = 0 from h]
  exact fun _ hw => ball_subset_closedBall (A.sub (A.outTo hw))

lemma rigidity {w : ℂ} (hw : w ∈ disk) (he : ‖dslope A.out 0 w‖ = 1) :
    A.U = disk ∧ ∀ z ∈ disk, A.out z = z*dslope A.out 0 w := by
  have hs := affine_of_mapsTo_ball_of_norm_dslope_eq_div A.dOut h.disk_bound hw
    (by rwa [div_one])
  have he' : ∀ z ∈ disk, A.out z = z*dslope A.out 0 w := by
    intro z hz
    simpa only [show A.out 0 = 0 from h,zero_add,sub_zero,smul_eq_mul] using hs hz
  refine ⟨Subset.antisymm A.sub ?_,he'⟩
  intro z hz
  have hm : z/dslope A.out 0 w ∈ disk := by
    rw [in_disk,norm_div,he,div_one]
    exact in_disk.mp hz
  have hn := A.outTo hm
  rwa [he' _ hm,div_mul_cancel₀ _ (norm_ne_zero_iff.mp (he.trans_ne one_ne_zero))] at hn

lemma strict {z : ℂ} (hz : z ∈ disk) (hn : A.U ≠ disk) : ‖dslope A.out 0 z‖ < 1 := by
  have ht := norm_dslope_le_div_of_mapsTo_ball A.dOut h.disk_bound hz
  rw [div_one] at ht
  exact lt_of_le_of_ne ht (fun e => hn (h.rigidity hz e).1)

lemma extra {z : ℂ} (hz : z ∈ disk) (hz' : 1/2 ≤ ‖z‖) :
    (1-‖z‖)*(1+(1-‖deriv A.out 0‖)^2/4) ≤ 1-‖A.out z‖ := by
  by_cases he : ‖deriv A.out 0‖ = 1
  · simpa [he] using sub_le_sub_left (h.norm_le hz) (1:ℝ)
  have hg : MapsTo (dslope A.out 0) disk disk := by
    intro w hw
    have hh := norm_dslope_le_div_of_mapsTo_ball A.dOut h.disk_bound hw
    rw [div_one] at hh
    apply in_disk.mpr
    refine lt_of_le_of_ne hh fun h' => he ?_
    have hx := (h.rigidity hw h').2
    have ht : A.out =ᶠ[𝓝 0] (fun z => z*dslope A.out 0 w) :=
      Eventually.mono (open_disk.mem_nhds zero_disk) fun _ => hx _
    rw [ht.deriv_eq,((hasDerivAt_id' (0:ℂ)).mul_const _).deriv,one_mul,h']
  have hd := (differentiableOn_dslope (open_disk.mem_nhds zero_disk)).mpr A.dOut
  have hh := disk_decay hd hg hz
  rw [dslope_same] at hh
  have hu := mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr (in_disk.mp (hg hz)).le)
  have hm : ‖z‖*‖dslope A.out 0 z‖ = ‖A.out z‖ := by
    rw [← norm_mul,slope_difference_zero,show A.out 0 = 0 from h,sub_zero]
  linarith

lemma boundary {x : ℂ} (hx : x ∈ circ) (hd : DifferentiableAt ℂ A.full x)
    (hy : A.full x ∈ circ) :
    1 + (1-‖deriv A.out 0‖)^2/4 ≤ ‖deriv A.full x‖ := by
  let z := fun t : ℝ => ((1-t:ℝ):ℂ)*x
  have he (t : ℝ) (ht : 0 < t) : ‖z t-x‖ = t := by
    rw [show z t-x = -(t:ℂ)*x by unfold z; push_cast; ring,norm_mul,norm_neg,
      on_circ.mp hx,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have ht : Tendsto z (𝓝[>] 0) (𝓝[≠] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hh : Continuous z := by unfold z; fun_prop
      simpa [show z 0 = x by simp [z]] using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mp (norm_pos_iff.mp ((show 0 < t from ht).trans_eq (he t ht).symm))
  apply ge_of_tendsto (hd.hasDerivAt.tendsto_slope.comp ht).norm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with t ht h'
  have h0 : 0 < t := ht
  have h1 : t < 1/2 := h'
  have hn : ‖z t‖ = 1-t := by
    unfold z
    rw [norm_mul,on_circ.mp hx,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hm := in_disk.mpr (hn.trans_lt (by linarith))
  have h2 := h.extra hm (by linarith)
  have h3 : 1-‖A.out (z t)‖ ≤ ‖A.out (z t)-A.full x‖ := by
    rw [norm_sub_rev,← on_circ.mp hy]
    exact norm_sub_norm_le _ _
  change _ ≤ ‖slope A.full x (z t)‖
  rw [slope_def_field,norm_div,he _ h0,A.full_in hm,le_div_iff₀ h0]
  rw [hn,sub_sub_cancel] at h2
  rw [mul_comm]
  exact h2.trans h3

end Atlas.Centered
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Ordinary boundary points of a normalized disk domain. -/

open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma rev_near {x z : ℂ} (hx : x ∈ circ) (hz : 1 < ‖z‖) :
    dist (rev z) x ≤ dist z x := by
  have hn : conj z ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_conj]; linarith)
  have he : rev z - x = x * conj (x-z) / conj z := by
    rw [rev,map_sub,eq_div_iff hn,sub_mul,inv_mul_cancel₀ hn,mul_sub,circle_mul hx]
  rw [dist_eq_norm_sub,he,norm_div,norm_mul,norm_conj,norm_conj,on_circ.mp hx,one_mul,
    norm_sub_rev,dist_eq_norm_sub]
  exact div_le_self (norm_nonneg _) hz.le

def Cap (U : Set ℂ) (x : ℂ) := ∃ r : ℝ, 0 < r ∧ ball x r ∩ disk ⊆ U

lemma Cap.near {U : Set ℂ} {x : ℂ} (h : Cap U x) : ∀ᶠ z in 𝓝 x, Cap U z := by
  obtain ⟨r,hr,hu⟩ := h
  filter_upwards [ball_mem_nhds x (half_pos hr)] with z hz
  refine ⟨r/2,half_pos hr,?_⟩
  rintro v ⟨hv,hw⟩
  exact hu ⟨mem_ball.mpr (by linarith [dist_triangle v z x,mem_ball.mp hv,mem_ball.mp hz]),hw⟩

lemma Cap.eventually {U : Set ℂ} {x : ℂ} (h : Cap U x) : ∀ᶠ z in 𝓝[disk] x, z ∈ U := by
  obtain ⟨r,hr,hu⟩ := h
  exact Eventually.mono (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))
    self_mem_nhdsWithin) (fun _ hx => hu hx)

lemma Cap.mono {U V : Set ℂ} {x : ℂ} (h : Cap U x) (hs : U ⊆ V) : Cap V x :=
  let ⟨r,hr,hu⟩ := h
  ⟨r,hr,hu.trans hs⟩

lemma Cap.twice {U : Set ℂ} {x : ℂ} (h : Cap U x) :
    ∃ r : ℝ, 0 < r ∧ ball x (2*r) ∩ disk ⊆ U :=
  let ⟨r,hr,hu⟩ := h
  ⟨r/2,half_pos hr,by rwa [mul_div_cancel₀ _ two_ne_zero]⟩

namespace Atlas
variable {A : Atlas} {x : ℂ}

structure Site (A : Atlas) (x : ℂ) : Prop where
  circ : x ∈ ReunionAux.circ
  cap : Cap A.U x

def Clear (A : Atlas) (x : ℂ) := ∀ᶠ z in 𝓝 x, z ∈ circ → Free A.out z

lemma site_chart {r : ℝ} (hc : A.Centered) (hx : x ∈ circ) (hr : 0 < r)
    (hr' : r < 1) (hs : ball x r ∩ disk ⊆ A.U) :
    BoundedHol A.reflected x r 2 ∧ ∀ z ∈ ball x r,
      (‖A.reflected z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.reflected z‖ = 1 ↔ ‖z‖ = 1) := by
  suffices h : ∀ z ∈ ball x r, DifferentiableAt ℂ A.reflected z ∧ ‖A.reflected z‖ ≤ 2 ∧
      (‖A.reflected z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.reflected z‖ = 1 ↔ ‖z‖ = 1) from
    ⟨⟨fun z hz => (h z hz).1.differentiableWithinAt, fun z hz => (h z hz).2.1⟩,
      fun z hz => (h z hz).2.2⟩
  intro z hz
  have hn : ‖z‖ < 2 := by
    rw [mem_ball,dist_eq_norm_sub] at hz
    linarith [norm_sub_norm_le z x,on_circ.mp hx]
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have hu := hs ⟨hz,in_disk.mpr h⟩
    have hv := in_disk.mp (A.inTo hu)
    rw [← A.refl_in hu] at hv
    exact ⟨A.refl_diff_in hu,by linarith,iff_of_true hv h,iff_of_false hv.ne h.ne⟩
  · have hc' : Cap A.U z := by
      refine ⟨r-dist z x,sub_pos.mpr hz,?_⟩
      rintro y ⟨hy,hm⟩
      exact hs ⟨mem_ball.mpr (by linarith [mem_ball.mp hy,dist_triangle y z x]),hm⟩
    obtain ⟨t,ht,hc''⟩ := hc'.twice
    have hv := A.cap_norm (on_circ.mpr h) ht hc''
    exact ⟨A.cap_holo (on_circ.mpr h) ht hc'',by linarith,
      iff_of_false (not_lt.mpr hv.ge) (not_lt.mpr h.ge),iff_of_true hv h⟩
  have hz0 := zero_lt_one.trans h
  have hn' := norm_pos_iff.mp hz0
  have hm := hs ⟨mem_ball.mpr ((rev_near hx h).trans_lt hz),
    in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h)⟩
  have hp := A.schwarz_center hc hm
  rw [norm_rev] at hp
  have ht := (inv_pos.mpr hz0).trans_le hp
  have he := A.refl_diff_out hn' hm (norm_pos_iff.mp ht)
  have he' : 1 < ‖A.reflected z‖ := by
    rw [A.refl_out hn' hm,norm_rev,one_lt_inv₀ ht]
    exact in_disk.mp (A.inTo hm)
  refine ⟨he,?_,iff_of_false (not_lt.mpr he'.le) (not_lt.mpr h.le),iff_of_false he'.ne' h.ne'⟩
  rw [A.refl_out hn' hm,norm_rev]
  exact (inv_le_comm₀ ht (by norm_num)).mpr ((inv_anti₀ hz0 hn.le).trans hp)

namespace Site
variable (h : A.Site x)
include h

lemma image : A.reflected x ∈ ReunionAux.circ := by
  obtain ⟨r,hr,hs⟩ := h.cap.twice
  exact on_circ.mpr (A.cap_norm h.circ hr hs)

lemma diff : DifferentiableAt ℂ A.reflected x := by
  obtain ⟨r,hr,hs⟩ := h.cap.twice
  exact A.cap_holo h.circ hr hs

lemma local_chart (hc : A.Centered) : AnalyticAt ℂ A.reflected x ∧
    ∀ᶠ z in 𝓝 x, (A.reflected z ∈ disk ↔ z ∈ disk) ∧
      (A.reflected z ∈ ReunionAux.circ ↔ z ∈ ReunionAux.circ) := by
  obtain ⟨r,hr,hs⟩ := h.cap
  obtain ⟨t,ht,ht'⟩ := exists_between (show 0 < min r 1 by positivity)
  have hp := lt_min_iff.mp ht'
  obtain ⟨hd,he⟩ := site_chart hc h.circ ht hp.2
    ((inter_subset_inter (ball_subset_ball hp.1.le) (Subset.refl _)).trans hs)
  refine ⟨hd.diff.analyticAt (ball_mem_nhds _ ht),?_⟩
  filter_upwards [ball_mem_nhds x ht] with z hz
  simpa only [in_disk,on_circ] using he z hz

lemma near_image : Tendsto A.inn (𝓝[disk] x) (𝓝[disk] (A.reflected x)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨h.diff.continuousAt.continuousWithinAt.tendsto.congr'
    (h.cap.eventually.mono fun _ hz => A.refl_in hz),h.cap.eventually.mono fun _ hz => A.inTo hz⟩

lemma out_tendsto (hc : A.Centered) : Tendsto A.out (𝓝[disk] (A.reflected x)) (𝓝 x) := by
  obtain ⟨ha,hf⟩ := h.local_chart hc
  have hn : 𝓝 (A.reflected x) ≤ map A.reflected (𝓝 x) := by
    apply ha.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro he
    obtain ⟨z,⟨hz,ht⟩,hm⟩ := mem_closure_iff_nhds.mp (circ_closure h.circ) _ (inter_mem he hf)
    have hw := ht.1.mpr hm
    rw [show A.reflected z = A.reflected x from hz] at hw
    exact (in_disk.mp hw).ne (on_circ.mp h.image)
  intro s hs
  have hp : ∀ᶠ z in 𝓝 x, z ∈ disk → z ∈ A.U := by
    obtain ⟨t,ht,hu⟩ := h.cap
    exact Eventually.mono (ball_mem_nhds x ht) fun _ hz hz' => hu ⟨hz,hz'⟩
  have hi : A.reflected '' (s ∩ {z | z ∈ disk → z ∈ A.U} ∩
      {z | (A.reflected z ∈ disk ↔ z ∈ disk) ∧
        (A.reflected z ∈ ReunionAux.circ ↔ z ∈ ReunionAux.circ)}) ∈ 𝓝 (A.reflected x) :=
    hn (image_mem_map (inter_mem (inter_mem hs hp) hf))
  change ∀ᶠ y in 𝓝[disk] (A.reflected x), A.out y ∈ s
  filter_upwards [mem_nhdsWithin_of_mem_nhds hi,self_mem_nhdsWithin] with y hy hy'
  obtain ⟨z,⟨⟨hz,hu⟩,ht⟩,rfl⟩ := hy
  have hm := hu (ht.1.mp hy')
  change A.out (A.reflected z) ∈ s
  rwa [A.refl_in hm,A.right z hm]

lemma full (hc : A.Centered) : A.full (A.reflected x) = x :=
  by
    rw [Atlas.full,doubled,ite_eq_left (on_circ.mp h.image).le]
    exact extendFrom_eq (circ_closure h.image) (h.out_tendsto hc)

lemma clear (hc : A.Centered) : Clear A (A.reflected x) := by
  obtain ⟨ha,hf⟩ := h.local_chart hc
  have hn : 𝓝 (A.reflected x) ≤ map A.reflected (𝓝 x) := by
    apply ha.eventually_constant_or_nhds_le_map_nhds.resolve_left
    intro he
    obtain ⟨z,⟨hz,ht⟩,hm⟩ := mem_closure_iff_nhds.mp (circ_closure h.circ) _ (inter_mem he hf)
    have hw := ht.1.mpr hm
    rw [show A.reflected z = A.reflected x from hz] at hw
    exact (in_disk.mp hw).ne (on_circ.mp h.image)
  filter_upwards [hn (image_mem_map (inter_mem h.cap.near hf))] with y hy
  obtain ⟨z,⟨hz,ht⟩,rfl⟩ := hy
  intro hy'
  have hs : A.Site z := ⟨ht.2.mp hy',hz⟩
  have he := (hs.out_tendsto hc).norm
  rw [on_circ.mp hs.circ] at he
  exact he

end Site
end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Reciprocal derivatives and quantitative bounds at a marked point. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

lemma boundary_deriv {x : ℂ} (hx : x ∈ circ) {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (he : f =ᶠ[𝓝[disk] x] g) : deriv f x = deriv g x := by
  have := circ_nb hx
  have hh : 𝓝[disk] x ≤ 𝓝[≠] x := by
    apply nhdsWithin_mono
    rintro y hy rfl
    exact (in_disk.mp hy).ne (on_circ.mp hx)
  have he' : f x = g x :=
    tendsto_nhds_unique ((hf.continuousAt.continuousWithinAt.tendsto (s := disk)).congr' he)
      hg.continuousAt.continuousWithinAt.tendsto
  have hs : slope f x =ᶠ[𝓝[disk] x] slope g x := by
    filter_upwards [he] with z hz
    rw [slope_def_field,slope_def_field,he',hz]
  exact tendsto_nhds_unique ((hf.hasDerivAt.tendsto_slope.mono_left hh).congr' hs)
    (hg.hasDerivAt.tendsto_slope.mono_left hh)

namespace Atlas

def J (A : Atlas) (x : ℂ) := ‖deriv A.reflected x‖
variable {A : Atlas} {x : ℂ}

lemma Centered.positive (hc : A.Centered) : 0 < ‖deriv A.out 0‖ :=
  lt_of_le_of_ne (norm_nonneg _) (fun e => by
    have h := hc.inverse
    rw [← e,zero_mul] at h
    exact zero_ne_one h)

lemma Clear.radius (h : A.Clear x) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ y ∈ circ, dist y x < 8*R → Free A.out y := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨R,hR,hb⟩ := exists_between (show 0 < min (r/8) 1 by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hb
  exact ⟨R,hR,h2,fun y hy hy' => hs (mem_ball.mpr (by linarith) : y ∈ ball x r) hy⟩

lemma Clear.hol (h : A.Clear x) (hc : A.Centered) (hx : x ∈ circ) :
    AnalyticAt ℂ A.full x := by
  obtain ⟨R,hr,hr',hf⟩ := h.radius
  have ha := hc.positive
  exact (hc.arc_holo hx (show 0 < ‖deriv A.out 0‖/4 by positivity)
    (by linarith) hr hr' hf).1.analyticAt (ball_mem_nhds _ hr)

lemma cap_of_clear (hc : A.Centered) (hx : x ∈ circ) {R : ℝ}
    (hr : 0 < R) (hr' : R < 1)
    (hf : ∀ y ∈ circ, dist y x < 8*R → Free A.out y) :
    ball (A.full x) (R/4) ∩ disk ⊆ A.U := by
  obtain ⟨hd,ht⟩ := hc.arc_holo hx (div_pos hc.positive (show (0:ℝ)<4 by norm_num))
    (by linarith) hr hr' hf
  have hi := Centered.arc_inj A hd ht
  have hv := on_circ.mpr ((ht _ (mem_ball_self hr)).2.mpr (on_circ.mp hx))
  have hd' := hd.differentiableAt (ball_mem_nhds x hr)
  have hl : 1 ≤ ‖deriv A.full x‖ :=
    le_trans (le_add_of_nonneg_right (by positivity)) (hc.boundary hx hd' hv)
  let v := fun z => x+(R:ℂ)*z
  have h0 : v 0 = x := by simp [v]
  have hm : MapsTo v disk (ball x R) := by
    intro z hz
    rw [mem_ball,dist_eq_norm_sub,show v z = x+(R:ℂ)*z from rfl,add_sub_cancel_left,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (in_disk.mp hz)
  have hin : InjOn v disk := fun _ _ _ _ he =>
    mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (add_left_cancel he)
  have hvd : Differentiable ℂ v := by unfold v; fun_prop
  have hh := koebe_quarter_ball_subset (hd.comp hvd.differentiableOn hm)
    (hi.comp hin hm) zero_disk
  have he : HasDerivAt v (R:ℂ) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add x)
  rw [deriv_comp 0 (by rwa [h0]) he.differentiableAt,he.deriv,Function.comp_apply,h0,
    norm_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hh
  rintro z ⟨hz,hz'⟩
  obtain ⟨w,hw,rfl⟩ := hh (ball_subset_ball (by nlinarith) hz)
  have hw' := in_disk.mpr ((ht (v w) (hm hw)).1.mp (in_disk.mp hz'))
  rw [Function.comp_apply,A.full_in hw']
  exact A.outTo hw'

namespace Site
variable (h : A.Site x)
include h

lemma reciprocal (hc : A.Centered) :
    ‖deriv A.full (A.reflected x)‖ * A.J x = 1 := by
  have hd := ((h.clear hc).hol hc h.image).differentiableAt
  have hh : A.full ∘ A.reflected =ᶠ[𝓝[disk] x] id := by
    filter_upwards [h.cap.eventually] with z hz
    rw [Function.comp_apply,A.refl_in hz,A.full_in (A.inTo hz),A.right _ hz,id_eq]
  have he := boundary_deriv h.circ (hd.comp x h.diff) differentiableAt_id hh
  rw [deriv_comp x hd h.diff,deriv_id] at he
  rw [J,← norm_mul,he,norm_one]

lemma positive (hc : A.Centered) : 0 < A.J x := by
  have hn := right_ne_zero_of_mul ((h.reciprocal hc).trans_ne one_ne_zero)
  exact lt_of_le_of_ne (norm_nonneg _) hn.symm

lemma jac_bound (hc : A.Centered) :
    (1+(1-‖deriv A.out 0‖)^2/4)*A.J x ≤ 1 := by
  have hd := ((h.clear hc).hol hc h.image).differentiableAt
  have hh := hc.boundary h.image hd (by rw [h.full hc]; exact h.circ)
  exact (mul_le_mul_of_nonneg_right hh (h.positive hc).le).trans_eq (h.reciprocal hc)

lemma le_one (hc : A.Centered) : A.J x ≤ 1 := by
  have hh := h.jac_bound hc
  have hp := h.positive hc
  exact le_trans (le_mul_of_one_le_left hp.le (le_add_of_nonneg_right (by positivity))) hh

lemma lt_one (hc : A.Centered) (hn : A.U ≠ disk) : A.J x < 1 := by
  have he := hc.strict zero_disk hn
  rw [dslope_same] at he
  have hl := h.positive hc
  have hp : 1 < 1+(1-‖deriv A.out 0‖)^2/4 := by
    have := sub_pos.mpr he
    exact lt_add_of_pos_right _ (by positivity)
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left hl hp) (h.jac_bound hc)

omit h in
lemma mark (h1 : A.Site 1) (hc : A.Centered) (he : A.reflected 1 = 1) :
    ∃ W : Window, W.CenteredMark A := by
  obtain ⟨R,hr,hr',hf⟩ := (h1.clear hc).radius
  rw [he] at hf
  let a := ‖deriv A.out 0‖/8
  have ha : 0 < a := div_pos hc.positive (by norm_num)
  obtain ⟨W,hR,hA⟩ := window_exists hr hr' ha
  refine ⟨W,?_,?_,?_,?_⟩
  · rw [hR,hA,show 1/a = 2/(2*a) by ring]
    exact hc.arc_bound one_circ (by positivity) (by unfold a; linarith) hr hr' hf
  · have hh := cap_of_clear hc one_circ hr hr' hf
    have hv : A.full 1 = 1 := by simpa only [he] using h1.full hc
    rw [hv] at hh
    exact (inter_subset_inter (ball_subset_ball (by unfold Window.r; rw [hR]; linarith))
      (Subset.refl _)).trans hh
  · simpa only [he] using h1.full hc
  · rw [show A.out 0 = 0 from hc,norm_zero]; norm_num

end Site
end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The sign and reality of the coefficients of the boundary coordinate. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma real_base (t : ℝ) : ‖I+(t:ℂ)‖^2 = 1+t^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  ring

lemma real_cay_derivative (t : ℝ) : ‖deriv cay (t:ℂ)‖ = 2/(1+t^2) := by
  rw [(cay_deriv (cay_ne (z := (t:ℂ)) (by simp))).deriv,norm_div,norm_mul,
    norm_neg,Complex.norm_ofNat,norm_I,mul_one,norm_pow,real_base]

lemma real_port_derivative (t : ℝ) : ‖deriv port (cay (t:ℂ))‖ = (1+t^2)/2 := by
  have hn := cay_ne (z := (t:ℂ)) (by simp)
  have he : 1+cay t = 2*I/(I+(t:ℂ)) := by unfold cay; field_simp; ring
  have hm : 1+cay t ≠ 0 := he.trans_ne (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hn)
  rw [(port_deriv hm).deriv,norm_div,norm_mul,norm_neg,Complex.norm_ofNat,norm_I,mul_one,
    norm_pow,he,norm_div,div_pow,real_base,norm_mul,Complex.norm_ofNat,norm_I,mul_one]
  have hp := charge_positive t
  field_simp

lemma real_axis_derivative {D : ℂ → ℂ} (hd : AnalyticAt ℂ D 0)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, (D t).im = 0) : (deriv D 0).im = 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
  have hh := (hd.dslope 0).continuousAt.tendsto.comp ht
  rw [dslope_same] at hh
  apply tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp hh)
  apply tendsto_const_nhds.congr'
  filter_upwards [hr.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)),self_mem_nhdsWithin]
    with t he h
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (show 0 < t from h).ne'
  have h0 : (D 0).im = 0 := by simpa using hr.self_of_nhds
  simp [Function.comp_def,dslope_of_ne _ hn,slope_def_field,div_ofReal_im,he,h0]

lemma real_axis_second {D : ℂ → ℂ} (hd : AnalyticAt ℂ D 0)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, (D t).im = 0) :
    (deriv (dslope D 0) 0).im = 0 := by
  apply real_axis_derivative (hd.dslope 0)
  filter_upwards [hr] with t ht
  by_cases he : (t:ℂ) = 0
  · rw [he,dslope_same]; exact real_axis_derivative hd hr
  have h0 : (D 0).im = 0 := by simpa using hr.self_of_nhds
  simp [dslope_of_ne _ he,slope_def_field,div_ofReal_im,ht,h0]

lemma upper_derivative {D : ℂ → ℂ} (hd : AnalyticAt ℂ D 0) (h0 : D 0 = 0)
    (hu : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ upper → D z ∈ upper) : 0 ≤ (deriv D 0).re := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => (t:ℂ)*I) := by fun_prop
    simpa using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hh := (hd.dslope 0).continuousAt.tendsto.comp ht
  rw [dslope_same] at hh
  apply ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hh)
  filter_upwards [ht.eventually hu,self_mem_nhdsWithin] with t he h
  have ht0 : 0 < t := h
  have hn := mul_ne_zero (ofReal_ne_zero.mpr ht0.ne') I_ne_zero
  have hm : 0 < (D ((t:ℂ)*I)).im := he (by simpa [upper])
  simp only [Function.comp_apply,dslope_of_ne _ hn,slope_def_field,h0,sub_zero,Complex.div_re,
    ofReal_re,ofReal_im,I_re,I_im,Complex.mul_im,Complex.mul_re,mul_zero,mul_one,zero_div,zero_add,add_zero,sub_self]
  exact div_nonneg (mul_nonneg hm.le ht0.le) (Complex.normSq_nonneg _)

namespace Atlas
variable {A : Atlas}

def half := planar A.chart

lemma real_value {t : ℝ} (hc : A.Site (cay (t:ℂ))) : ((A.half t).im) = 0 := by
  rw [half,planar,Function.comp_apply,chart,port_im,on_circ.mp hc.image]
  norm_num

lemma half_norm {t : ℝ} (hx : A.Site (cay (t:ℂ))) (hn : 1+A.chart t ≠ 0) :
    ‖deriv A.half t‖ = (1+(A.half t).re^2) * A.J (cay t) / (1+t^2) := by
  have hd := cay_diff (cay_ne (z := (t:ℂ)) (by simp))
  have hf : DifferentiableAt ℂ A.chart t := hx.diff.comp _ hd
  have he : cay ((A.half t).re:ℂ) = A.chart t := by
    have hh : ((A.half t).re:ℂ) = A.half t := Complex.ext (by simp) (by simp [real_value hx])
    rw [hh]
    exact cay_port hn
  rw [half,planar,deriv_comp _ (port_diff hn) hf,norm_mul,
    show ‖deriv port (A.chart t)‖ = (1+(A.half t).re^2)/2 by
      simpa only [he] using real_port_derivative (A.half t).re]
  change (1+(A.half t).re^2)/2 * ‖deriv (A.reflected ∘ cay) (t:ℂ)‖ = _
  rw [deriv_comp _ hx.diff hd,norm_mul,real_cay_derivative]
  change _ = (1+(A.half t).re^2)*‖deriv A.reflected (cay t)‖/(1+t^2)
  ring

lemma angular {t : ℝ} (hc : A.Centered) (hx : A.Site (cay (t:ℂ))) (hn : 1+A.chart t ≠ 0) :
    Real.exp (angularLog A.half t) = A.J (cay t) := by
  have hp := hx.positive hc
  unfold angularLog
  rw [half_norm hx hn,Real.log_div (by positivity) (by positivity),Real.log_mul
    (charge_positive _).ne' hp.ne',sub_add_cancel,add_sub_cancel_left,Real.exp_log hp]


structure Pin (A : Atlas) : Prop where
  center : A.Centered
  site : A.Site 1
  tip : A.reflected 1 = 1

namespace Pin
variable (h : A.Pin)
include h

lemma mark : ∃ W : Window, W.CenteredMark A := Site.mark h.site h.center h.tip

lemma zero : A.half 0 = 0 := by
  rw [half,planar,Function.comp_apply,chart,cay_zero,h.tip,port_one]

lemma near : ∀ᶠ z in 𝓝 (0:ℂ), Cap A.U (cay z) := by
  have ht := (cay_diff (by simp : I+(0:ℂ) ≠ 0)).continuousAt.tendsto
  rw [cay_zero] at ht
  exact ht.eventually h.site.cap.near

lemma hol : AnalyticAt ℂ A.half 0 := by
  have hd : AnalyticAt ℂ cay 0 := by
    unfold cay
    fun_prop (disch := simp)
  have ht : AnalyticAt ℂ A.reflected (cay 0) := by
    rw [cay_zero]; exact (h.site.local_chart h.center).1
  have hc : AnalyticAt ℂ A.chart 0 := ht.comp hd
  have hn : 1+A.chart 0 ≠ 0 := by rw [chart,cay_zero,h.tip]; norm_num
  unfold half planar Function.comp port
  fun_prop (disch := exact hn)

lemma real : ∀ᶠ t : ℝ in 𝓝 0, (A.half t).im = 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto (0:ℝ))
  filter_upwards [ht.eventually h.near] with t ht'
  exact real_value ⟨cay_real _,ht'⟩

lemma upper_map : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ upper → A.half z ∈ upper := by
  have ht := (cay_diff (by simp : I+(0:ℂ) ≠ 0)).continuousAt.tendsto
  rw [cay_zero] at ht
  obtain ⟨r,hr,hs⟩ := h.site.cap
  filter_upwards [ht.eventually (ball_mem_nhds _ hr)] with z hz
  intro hm
  have hu := hs ⟨hz,cay_maps hm⟩
  rw [half,planar,Function.comp_apply,chart,A.refl_in hu]
  exact port_maps (A.inTo hu)

lemma norm : ‖deriv A.half 0‖ = A.J 1 := by
  have hh : A.Site (cay ((0:ℝ):ℂ)) := by simpa [cay_zero] using h.site
  have hn : 1+A.chart ((0:ℝ):ℂ) ≠ 0 := by rw [ofReal_zero,chart,cay_zero,h.tip]; norm_num
  simpa [h.zero,cay_zero] using half_norm hh hn

lemma derivative : deriv A.half 0 = (A.J 1:ℂ) := by
  have ht := upper_derivative h.hol h.zero h.upper_map
  have he : deriv A.half 0 = ((deriv A.half 0).re:ℂ) :=
    Complex.ext (by simp) (by simp [real_axis_derivative h.hol h.real])
  have hh := congrArg (fun z : ℂ => ‖z‖) he
  rw [h.norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hh
  exact he.trans (congrArg ofReal hh.symm)

lemma second : ∃ w : ℝ, deriv (dslope A.half 0) 0 = (A.J 1:ℂ)*w := by
  let v := deriv (dslope A.half 0) 0
  have he : v = (v.re:ℂ) := Complex.ext (by simp) (by simp [v,real_axis_second h.hol h.real])
  exact ⟨v.re / A.J 1, he.trans (by rw [ofReal_div,mul_div_cancel₀ _
    (ofReal_ne_zero.mpr (h.site.positive h.center).ne')])⟩

end Pin
end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Transformation laws for the sites of a conformal chart. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma Cap.of_eventually {U : Set ℂ} {x : ℂ} (h : ∀ᶠ z in 𝓝[disk] x, z ∈ U) : Cap U x := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨r,hr,hs⟩

lemma mul_circ {x y : ℂ} (hx : x ∈ circ) (hy : y ∈ circ) : x*y ∈ circ := by
  rw [on_circ,norm_mul,on_circ.mp hx,on_circ.mp hy,one_mul]

lemma circle_rotate {x z : ℂ} (hx : x ∈ circ) :
    Tendsto (fun u => x*u) (𝓝[disk] z) (𝓝[disk] (x*z)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.mul continuousAt_id).continuousWithinAt.tendsto,
    Eventually.mono self_mem_nhdsWithin fun _ hw => (circ_disk hx).mpr hw⟩

lemma boundary_rule {A B : Atlas} {x y : ℂ} {g h : ℂ → ℂ} (hx : A.Site x) (hy : B.Site y)
    (hg : DifferentiableAt ℂ g x) (hgy : g x = y)
    (hh : DifferentiableAt ℂ h (A.reflected x))
    (he : ∀ᶠ z in 𝓝[disk] x, h (A.reflected z) = B.reflected (g z)) :
    h (A.reflected x) = B.reflected y ∧
      ‖deriv h (A.reflected x)‖ * A.J x = B.J y * ‖deriv g x‖ := by
  subst y
  have := circ_nb hx.circ
  have hf := hh.comp x hx.diff
  have hf' := hy.diff.comp x hg
  have hv := boundary_deriv hx.circ hf hf' he
  rw [deriv_comp _ hh hx.diff,deriv_comp _ hy.diff hg] at hv
  refine ⟨?_,?_⟩
  · exact tendsto_nhds_unique (hf.continuousAt.continuousWithinAt.tendsto
      (s := disk)) (hf'.continuousAt.continuousWithinAt.tendsto.congr' (Filter.EventuallyEq.symm he))
  simp only [Atlas.J,← norm_mul,hv]

namespace Atlas
variable {A : Atlas} {x y z w : ℂ}

lemma Centered.twist (hc : A.Centered) (hx : x ∈ circ) (hy : y ∈ circ) :
    (A.twist hx hy).Centered := by
  change conj x*A.out (y*0) = 0
  rw [mul_zero,show A.out 0 = 0 from hc,mul_zero]

lemma Centered.twist_rad (hc : A.Centered) (hx : x ∈ circ) (hy : y ∈ circ) :
    (A.twist hx hy).innerRadius = A.innerRadius := by
  have hh := (hc.twist hx hy).inverse
  rw [A.twist_deriv] at hh
  exact mul_left_cancel₀ hc.positive.ne' (hh.trans hc.inverse.symm)

set_option maxHeartbeats 700000 in
lemma rotateSites (hx : x ∈ circ) (hy : y ∈ circ) (hz : z ∈ circ)
    (ht : A.Site (x*z)) :
    (A.twist hx hy).Site z ∧ (A.twist hx hy).reflected z = conj y*A.reflected (x*z) ∧
    (A.twist hx hy).J z = A.J (x*z) := by
  have hs : (A.twist hx hy).Site z :=
    ⟨hz,Cap.of_eventually ((circle_rotate hx).eventually ht.cap.eventually)⟩
  have hg := (hasDerivAt_id' z).const_mul x
  have hh := (hasDerivAt_id' (A.reflected (x*z))).const_mul (conj y)
  have he : ∀ᶠ w in 𝓝[disk] z,
      conj y*A.reflected (x*w) = (A.twist hx hy).reflected w := by
    filter_upwards [hs.cap.eventually] with w hw
    rw [(A.twist hx hy).refl_in hw,A.refl_in (show x*w ∈ A.U from hw)]
    rfl
  have hd : DifferentiableAt ℂ ((fun a => conj y*a) ∘ A.reflected ∘ (fun b => x*b)) z :=
    hh.differentiableAt.comp z (ht.diff.comp z hg.differentiableAt)
  have := circ_nb hz
  have hv : ((fun a => conj y*a) ∘ A.reflected ∘ (fun b => x*b)) =ᶠ[𝓝[disk] z]
      (A.twist hx hy).reflected := he
  refine ⟨hs,tendsto_nhds_unique (hs.diff.continuousAt.continuousWithinAt.tendsto (s := disk))
    (hd.continuousAt.continuousWithinAt.tendsto.congr' hv),?_⟩
  have hr := boundary_deriv hz hd hs.diff hv
  have hf := hh.comp_of_eq z (ht.diff.hasDerivAt.comp_of_eq z hg rfl) rfl
  rw [J,← hr,hf.deriv,mul_one,mul_one,norm_mul,norm_mul,norm_conj,
    on_circ.mp hx,on_circ.mp hy,mul_one,one_mul]
  rfl

variable {s : Height} {r : ℝ} {H : Hull r}

lemma Centered.after (hc : A.Centered) (he : H.U = A.cutDomain s) :
    (A.after H he).Centered := by
  change s.slit.inn (A.out (H.out 0)) = 0
  rw [H.center,show A.out 0 = 0 from hc]
  exact (show s.slit.Centered from s.pole_out).atZero

lemma Centered.after_rad (hc : A.Centered) (he : H.U = A.cutDomain s) :
    (A.after H he).innerRadius = A.innerRadius*H.scale/((1-s.d^2)⁻¹) := by
  have hn := sub_pos.mpr s.sq_lt
  have ha := s.slit.out_diff zero_disk
  have hb : DifferentiableAt ℂ A.inn (s.slit.out 0) := by rw [s.pole_out]; exact A.in_diff hc.zero
  have hg : DifferentiableAt ℂ H.inn ((A.inn ∘ s.slit.out) 0) := by
    rw [Function.comp_apply,s.pole_out,hc.atZero]; exact H.in_diff H.zero_mem
  change ‖deriv (H.inn ∘ A.inn ∘ s.slit.out) 0‖ = _
  rw [deriv_comp _ hg (hb.comp _ ha),deriv_comp _ hb ha,Function.comp_apply,s.pole_out,hc.atZero,
    s.pole_deriv,H.normalized,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos H.scale_pos,abs_of_pos hn]
  unfold innerRadius
  rw [div_inv_eq_mul]
  ring

lemma after_site (he : H.U = A.cutDomain s) (hx : A.Site x) (hg : s.slit.Site x)
    (hh : H.toAtlas.Site (A.reflected x)) :
    (A.after H he).Site (s.slit.reflected x) ∧
    (A.after H he).reflected (s.slit.reflected x) = H.reflected (A.reflected x) ∧
    (A.after H he).J (s.slit.reflected x) * s.slit.J x = H.toAtlas.J (A.reflected x)*A.J x := by
  have hc := (show s.slit.Centered from s.pole_out)
  have ht : Tendsto s.slit.out (𝓝[disk] (s.slit.reflected x)) (𝓝[disk] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg.out_tendsto hc,Eventually.mono self_mem_nhdsWithin
      fun _ hw => s.slit.sub (s.slit.outTo hw)⟩
  have hs : (A.after H he).Site (s.slit.reflected x) :=
    ⟨hg.image,Cap.of_eventually (show ∀ᶠ z in 𝓝[disk] (s.slit.reflected x),
      z ∈ disk ∧ s.slit.out z ∈ A.U from
        (show ∀ᶠ z in 𝓝[disk] (s.slit.reflected x), z ∈ disk from self_mem_nhdsWithin).and
          (ht.eventually hx.cap.eventually))⟩
  have he' : ∀ᶠ z in 𝓝[disk] x, H.reflected (A.reflected z) =
      (A.after H he).reflected (s.slit.reflected z) := by
    filter_upwards [hx.cap.eventually,hg.cap.eventually,hx.near_image.eventually hh.cap.eventually,
      hg.near_image.eventually hs.cap.eventually] with z h1 h2 h3 h4
    rw [A.refl_in h1,s.slit.refl_in h2,H.refl_in h3,(A.after H he).refl_in h4]
    change _ = H.inn (A.inn (s.slit.out (s.slit.inn z)))
    rw [s.slit.right z h2]
  obtain ⟨hv,hj⟩ := boundary_rule hx hs hg.diff rfl hh.diff he'
  exact ⟨hs,hv.symm,hj.symm⟩

end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end
