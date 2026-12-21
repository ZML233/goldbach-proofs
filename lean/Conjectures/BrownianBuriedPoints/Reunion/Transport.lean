import Mathlib
import Conjectures.BrownianBuriedPoints.Reunion.Conformal
import Conjectures.BrownianBuriedPoints.Landing.RiemannMap

section

/-
SPDX-License-Identifier: Apache-2.0

Uniform estimates for bounded holomorphic functions on disks. The
ultrafilter is used only to take limits in compact sets without
having to reindex the family of charts.
-/
open Set Metric Filter Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι : Type*} {u : Ultrafilter ι}

lemma compact_limit {X : Type*} [TopologicalSpace X] {S : Set X} (hs : IsCompact S)
    {f : ι → X} (hf : ∀ᶠ i in (u : Filter ι), f i ∈ S) :
    ∃ x ∈ S, Tendsto f u (𝓝 x) :=
  hs.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr hf)

lemma bounded_limit {X : Type*} [NormedAddCommGroup X] [ProperSpace X] {M : ℝ}
    {f : ι → X} (hf : ∀ᶠ i in (u : Filter ι), ‖f i‖ ≤ M) :
    ∃ x : X, Tendsto f u (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := compact_limit (u := u) (f := f) (isCompact_closedBall (0:X) M)
    (by simpa only [mem_closedBall,dist_zero_right] using hf)
  exact ⟨x,hx⟩

lemma ultra_forall {X : Type*} [Nonempty X] {S : ι → Set X} {P : ι → X → Prop}
    (h : ∀ w : ι → X, (∀ᶠ i in (u : Filter ι), w i ∈ S i) →
      ∀ᶠ i in (u : Filter ι), P i (w i)) :
    ∀ᶠ i in (u : Filter ι), ∀ z ∈ S i, P i z := by
  classical
  by_contra hc
  have he := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hc)
  push Not at he
  let v : ι → X := fun i => if hi : ∃ z ∈ S i, ¬ P i z then hi.choose else Classical.arbitrary X
  have hv : ∀ᶠ i in (u : Filter ι), v i ∈ S i ∧ ¬ P i (v i) := by
    filter_upwards [he] with i hi
    simp only [v,dite_eq_left hi]
    exact hi.choose_spec
  exact ((h v (hv.mono fun _ h' => h'.1)).and hv).exists.elim fun _ hx => hx.2.2 hx.1

structure BoundedHol (f : ℂ → ℂ) (x : ℂ) (R M : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (ball x R)
  bound : ∀ z ∈ ball x R, ‖f z‖ ≤ M

namespace BoundedHol
variable {f : ℂ → ℂ} {x : ℂ} {R M : ℝ}

lemma mono (h : BoundedHol f x R M) {y : ℂ} {s : ℝ} (hs : ball y s ⊆ ball x R) :
    BoundedHol f y s M := ⟨h.diff.mono hs,fun _ hz => h.bound _ (hs hz)⟩

lemma subball (h : BoundedHol f x R M) {y : ℂ} (hy : dist y x ≤ R/2) :
    BoundedHol f y (R/2) M := by
  apply h.mono
  intro w hw
  rw [mem_ball] at *
  linarith [dist_triangle w y x]

lemma image (h : BoundedHol f x R M) (hr : 0 < R) :
    MapsTo f (ball x R) (closedBall (f x) (2*M)) := by
  intro y hy
  rw [mem_closedBall,dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (by linarith [h.bound _ hy,h.bound x (mem_ball_self hr)])

lemma slope (h : BoundedHol f x R M) (hr : 0 < R) :
    BoundedHol (dslope f x) x R (2*M/R) :=
  ⟨(differentiableOn_dslope (ball_mem_nhds _ hr)).mpr h.diff,
    fun _ hz => norm_dslope_le_div_of_mapsTo_ball h.diff (h.image hr) hz⟩

lemma derivative (h : BoundedHol f x R M) (hr : 0 < R) :
    BoundedHol (deriv f) x (R/2) (2*M/(R/2)) := by
  refine ⟨(h.diff.deriv isOpen_ball).mono (ball_subset_ball (half_le_self hr.le)),?_⟩
  intro z hz
  have hd := h.subball (mem_ball.mp hz).le
  exact norm_deriv_le_div_of_mapsTo_ball hd.diff (hd.image (half_pos hr)) (half_pos hr)

lemma value (h : BoundedHol f x R M) (hr : 0 < R) : ‖f x‖ ≤ M :=
  h.bound x (mem_ball_self hr)

lemma change (h : BoundedHol f x R M) (hr : 0 < R) {y : ℂ} (hy : y ∈ ball x R) :
    ‖f y - f x‖ ≤ (2*M/R)*‖y-x‖ := by
  simpa only [dist_eq_norm_sub] using dist_le_div_mul_dist_of_mapsTo_ball h.diff (h.image hr) hy

lemma deriv_bound (h : BoundedHol f x R M) (hr : 0 < R) : ‖deriv f x‖ ≤ 2*M/R :=
  norm_deriv_le_div_of_mapsTo_ball h.diff (h.image hr) hr

end BoundedHol

lemma slope_two (f : ℂ → ℂ) {R : ℝ} (hr : 0 < R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) :
    deriv (deriv f) 0 = 2 * deriv (dslope f 0) 0 := by
  let g := dslope f 0
  have hg := (differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hd
  have hde : deriv f =ᶠ[𝓝 0] (fun z => g z + z*deriv g z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    have ht := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hv := ((hasDerivAt_id' z).mul ht).const_add (f 0)
    have he : (fun w => f 0 + w*g w) = f := by
      ext1 w
      have hw := sub_smul_dslope f 0 w
      rw [sub_zero,smul_eq_mul] at hw
      exact (add_comm _ _).trans (by rw [hw,sub_add_cancel])
    have hw : HasDerivAt f (1 * g z + z * deriv g z) z := by
      apply hv.congr_of_eventuallyEq
      exact Eventually.of_forall (fun w => (congrFun he w).symm)
    simpa only [one_mul] using hw.deriv
  have hg0 := (hg.differentiableAt (ball_mem_nhds 0 hr)).hasDerivAt
  have hdg := ((hg.deriv isOpen_ball).differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
  rw [hde.deriv_eq]
  apply (hg0.add ((hasDerivAt_id' (0:ℂ)).mul hdg)).deriv.trans
  ring

variable {l : Filter ι} {R M : ℝ} {f : ι → ℂ → ℂ} {x y : ι → ℂ}

lemma bounded_shift (hr : 0 < R) (hb : ∀ᶠ i in l, BoundedHol (f i) (x i) R M)
    (hy : Tendsto (fun i => y i-x i) l (𝓝 0)) :
    Tendsto (fun i => f i (y i)-f i (x i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => 2*M/R * ‖y i-x i‖) l (𝓝 0) := by
    simpa using hy.norm.const_mul (2*M/R)
  apply squeeze_zero_norm' _ ht
  filter_upwards [hb,hy.eventually (ball_mem_nhds 0 hr)] with i hi hw
  apply hi.change hr
  simpa only [mem_ball,dist_zero_right,dist_eq_norm_sub,sub_zero] using hw

lemma slope_shift (hr : 0 < R) (hb : ∀ᶠ i in l, BoundedHol (f i) (x i) R M)
    (hy : Tendsto (fun i => y i-x i) l (𝓝 0)) :
    Tendsto (fun i => dslope (f i) (x i) (y i) - deriv (f i) (x i)) l (𝓝 0) := by
  simpa only [dslope_same] using bounded_shift (f := fun i => dslope (f i) (x i))
    hr (hb.mono fun _ h => h.slope hr) hy

lemma bounded_arg {a b : ℂ} (hr : 0 < R)
    (hb : ∀ᶠ i in l, BoundedHol (f i) a R M)
    (hx : Tendsto (fun i => f i a) l (𝓝 b)) (hy : Tendsto y l (𝓝 a)) :
    Tendsto (fun i => f i (y i)) l (𝓝 b) := by
  have ht := bounded_shift (x := fun _ => a) (y := y) hr hb (by simpa using hy.sub_const a)
  simpa only [sub_add_cancel,zero_add] using ht.add hx

lemma slope_arg {a b : ℂ} (hr : 0 < R)
    (hb : ∀ᶠ i in l, BoundedHol (f i) a R M)
    (hx : Tendsto (fun i => deriv (f i) a) l (𝓝 b)) (hy : Tendsto y l (𝓝 a)) :
    Tendsto (fun i => dslope (f i) a (y i)) l (𝓝 b) := by
  exact bounded_arg (f := fun i => dslope (f i) a) hr (hb.mono fun _ h => h.slope hr)
    (by simpa only [dslope_same] using hx) hy

lemma sphere_small {S : ℝ} (hr : 0 < R) (hs : R < S)
    (hd : ∀ᶠ i in (u : Filter ι), DifferentiableOn ℂ (f i) (ball 0 S))
    (h : ∀ v : ι → ℂ, (∀ᶠ i in (u : Filter ι), v i ∈ sphere 0 R) →
      Tendsto (fun i => f i (v i)) u (𝓝 0))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in (u : Filter ι), BoundedHol (f i) 0 R a := by
  have hb : ∀ᶠ i in (u : Filter ι), ∀ w ∈ sphere (0:ℂ) R, ‖f i w‖ ≤ a := by
    apply ultra_forall
    intro v hv
    filter_upwards [(h v hv).eventually (ball_mem_nhds 0 ha)] with i hi
    simpa only [mem_ball,dist_zero_right] using (show dist (f i (v i)) 0 ≤ a from
      (mem_ball.mp hi).le)
  filter_upwards [hb,hd] with i hi hi'
  refine ⟨hi'.mono (ball_subset_ball hs.le),?_⟩
  intro z hz
  apply norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hi'.diffContOnCl_ball (closedBall_subset_ball hs)) _ (subset_closure hz)
  rwa [frontier_ball _ hr.ne']

lemma sphere_limit {S : ℝ} (hr : 0 < R) (hs : R < S)
    (hd : ∀ᶠ i in (u : Filter ι), DifferentiableOn ℂ (f i) (ball 0 S))
    (h : ∀ v : ι → ℂ, (∀ᶠ i in (u : Filter ι), v i ∈ sphere 0 R) →
      Tendsto (fun i => f i (v i)) u (𝓝 0))
    (hy : Tendsto y u (𝓝 0)) :
    Tendsto (fun i => f i 0) u (𝓝 0) ∧
      Tendsto (fun i => dslope (f i) 0 (y i)) u (𝓝 0) := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [sphere_small hr hs hd h (half_pos he)] with i hi
    rw [dist_zero_right]
    exact (hi.value hr).trans_lt (half_lt_self he)
  · rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [sphere_small hr hs hd h (by positivity : 0 < e*R/4),
      hy.eventually (ball_mem_nhds 0 hr)] with i hi hi'
    rw [dist_zero_right]
    exact ((hi.slope hr).bound _ hi').trans_lt (by rw [div_lt_iff₀ hr]; nlinarith)

lemma slope_difference (f : ℂ → ℂ) (z w : ℂ) :
    (w-z)*dslope f z w = f w-f z := sub_smul_dslope f z w

lemma slope_difference_zero (f : ℂ → ℂ) (w : ℂ) :
    w*dslope f 0 w = f w-f 0 := by simpa only [sub_zero] using slope_difference f 0 w

lemma two_terms (f : ℂ → ℂ) (w : ℂ) :
    f w = f 0 + w*deriv f 0 + w^2 * dslope (dslope f 0) 0 w := by
  have h := slope_difference_zero (dslope f 0) w
  rw [dslope_same] at h
  linear_combination -slope_difference_zero f w - w*h

lemma mul_err {f g : ι → ℂ} {a : ℂ} (hf : Tendsto f l (𝓝 0))
    (hg : Tendsto g l (𝓝 a)) : Tendsto (fun i => f i*g i) l (𝓝 0) := by
  simpa only [zero_mul] using hf.mul hg

lemma ev_norm_lt {f : ι → ℂ} {a : ℂ} {r : ℝ} (hf : Tendsto f l (𝓝 a)) (ha : ‖a‖ < r) :
    ∀ᶠ i in l, ‖f i‖ < r := hf.norm.eventually (gt_mem_nhds ha)

lemma ev_norm_pos {f : ι → ℂ} {a : ℂ} {r : ℝ} (hf : Tendsto f l (𝓝 a)) (ha : r < ‖a‖) :
    ∀ᶠ i in l, r < ‖f i‖ := hf.norm.eventually (lt_mem_nhds ha)

lemma transfer_ultra {p : ι → Prop} (h : ∀ v : Ultrafilter ι, (v : Filter ι) ≤ l →
    ∀ᶠ i in (v : Filter ι), p i) : ∀ᶠ i in l, p i := by
  by_contra hh
  have hb : (l ⊓ 𝓟 {i | ¬ p i}).NeBot := frequently_iff_neBot.mp (not_eventually.mp hh)
  obtain ⟨v,hv⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {i | ¬ p i})
  obtain ⟨i,hp,hp'⟩ := ((h v (le_trans hv inf_le_left)).and
    (show ∀ᶠ i in (v : Filter ι), ¬p i from le_principal_iff.mp (le_trans hv inf_le_right))).exists
  exact hp' hp

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Removing a straight slit and changing the normalization at the pole.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma excise {s t n : Set ℂ} (hc : IsPreconnected s) (ht : t ⊆ s)
    (hto : IsOpen t) (hno : IsOpen n) (hs : s ⊆ t ∪ n) (hn : IsPreconnected (t ∩ n)) :
    IsPreconnected t := by
  intro u v hu hv huv h1 h2
  by_cases h3 : (t ∩ n ∩ u).Nonempty
  · by_cases h4 : (t ∩ n ∩ v).Nonempty
    · obtain ⟨z,hz,hz'⟩ := hn u v hu hv (inter_subset_left.trans huv) h3 h4
      exact ⟨z,hz.1,hz'⟩
    obtain ⟨x,hx,hux⟩ := h1
    obtain ⟨y,hy,hvy⟩ := h2
    have he : s ⊆ (u ∪ n) ∪ (t ∩ v) := by
      intro z hz
      rcases hs hz with ha|ha
      · exact (huv ha).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr ⟨ha,h⟩)
      exact Or.inl (Or.inr ha)
    obtain ⟨z,_,hu',hz,hv'⟩ := hc _ _ (hu.union hno) (hto.inter hv) he
      ⟨x,ht hx,Or.inl hux⟩ ⟨y,ht hy,hy,hvy⟩
    exact ⟨z,hz,hu'.resolve_right (fun h => h4 ⟨z,⟨hz,h⟩,hv'⟩),hv'⟩
  obtain ⟨x,hx,hux⟩ := h1
  obtain ⟨y,hy,hvy⟩ := h2
  have he : s ⊆ (t ∩ u) ∪ (v ∪ n) := by
    intro z hz
    rcases hs hz with ha|ha
    · exact (huv ha).elim (fun h => Or.inl ⟨ha,h⟩) (fun h => Or.inr (Or.inl h))
    exact Or.inr (Or.inr ha)
  obtain ⟨z,_,⟨hz,hu'⟩,hv'⟩ := hc _ _ (hto.inter hu) (hv.union hno) he
    ⟨x,ht hx,hx,hux⟩ ⟨y,ht hy,Or.inl hvy⟩
  exact ⟨z,hz,hu',hv'.resolve_right (fun h => h3 ⟨z,⟨hz,h⟩,hu'⟩)⟩

lemma off_open (d : ℝ) : IsOpen (off d) :=
  upper_open.inter ((isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_const continuous_im))

lemma off_cap {d r : ℝ} (hd : 0 < d) (hr : d < r) :
    IsPreconnected (ball (0:ℂ) r ∩ off d) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  let x := (b:ℂ)*I
  have hp := hd.trans hb
  have h1 : x ∈ ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right,show x = (b:ℂ)*I from rfl,norm_mul,norm_I,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_one]
    exact hb'
  have h2 : x ∈ off d := by simp [x,off,upper,hp,hb]
  have hc : StarConvex ℝ x (off d) := by
    intro z hz a c ha hc hac
    have hi : 0 < z.im := hz.1
    have hx : (a • x + c • z).im = a*b+c*z.im := by simp [x]
    have hy : (a • x + c • z).re = c*z.re := by simp [x]
    constructor
    · change 0 < (a • x + c • z).im
      rw [hx]
      rcases hc.eq_or_lt with h|h
      · rw [← h,zero_mul,add_zero]
        have : 0 < a := by linarith
        positivity
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    rw [hx,hy]
    by_cases hzero : c = 0
    · right
      rw [hzero,zero_mul,add_zero,show a = 1 by linarith,one_mul]; exact hb
    rcases hz.2 with h|h
    · exact Or.inl (mul_ne_zero hzero h)
    right
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb.le),mul_pos (lt_of_le_of_ne hc (Ne.symm hzero))
      (sub_pos.mpr h)]
  exact (((convex_ball _ _).starConvex h1).inter hc).isPathConnected ⟨h1,h2⟩ |>.isConnected.isPreconnected

lemma scale_up {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ upper) : (a:ℂ)*z ∈ upper := by
  simpa [upper] using mul_pos ha (show 0 < z.im from hz)

structure Height where
  d : ℝ
  pos : 0 < d
  small : d < 1

namespace Height
variable (s : Height)

def b := rise 0 s.d
lemma sq_lt : s.d^2 < 1 := by nlinarith [s.pos,s.small]
lemma b_pos : 0 < s.b := (rise_bounds le_rfl (by norm_num) s.sq_lt).1
lemma b_le : s.b ≤ 1 := (rise_bounds le_rfl (by norm_num) s.sq_lt).2
lemma high_eq : high 0 s.d = 1 := by simpa using rise_eq le_rfl (by norm_num) s.sq_lt
lemma b_eq : s.b^2 = 1-s.d^2 := by
  have ht : high 0 s.d ^ 2 = s.b^2+s.d^2 := Real.sq_sqrt (by positivity)
  rw [s.high_eq] at ht
  linarith
lemma b_ne : (s.b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.b_pos.ne'

def push (z : ℂ) := tip s.d (s.b*z)
def pull (z : ℂ) := unzip s.d z/(s.b:ℂ)
lemma push_off {z : ℂ} (hz : z ∈ upper) : s.push z ∈ off s.d :=
  tip_off (scale_up s.b_pos hz) _
lemma pull_upper {z : ℂ} (hz : z ∈ off s.d) : s.pull z ∈ upper := by
  rw [pull,div_eq_inv_mul,← Complex.ofReal_inv]
  exact scale_up (inv_pos.mpr s.b_pos) (unzip_pos s.pos.le hz)
lemma pull_push {z : ℂ} (hz : z ∈ upper) : s.pull (s.push z) = z := by
  rw [pull,push,unzip_tip s.pos.le (scale_up s.b_pos hz),mul_div_cancel_left₀ _ s.b_ne]
lemma push_pull {z : ℂ} (hz : z ∈ off s.d) : s.push (s.pull z) = z := by
  rw [pull,push,mul_div_cancel₀ _ s.b_ne,tip_unzip s.pos.le hz]
lemma push_diff {z : ℂ} (hz : z ∈ upper) : DifferentiableAt ℂ s.push z :=
  (tip_diff (scale_up s.b_pos hz) _).comp z
    ((hasDerivAt_id' z).differentiableAt.const_mul (s.b:ℂ))
lemma pull_diff {z : ℂ} (hz : z ∈ off s.d) : DifferentiableAt ℂ s.pull z :=
  (unzip_diff s.pos.le hz).div_const _
lemma push_eq : s.push = normalized 0 s.d := by ext1 z; simp [b,push,normalized,oval]
lemma push_I : s.push I = I := by rw [s.push_eq,norm_pole le_rfl (by norm_num) s.sq_lt]
lemma push_deriv : HasDerivAt s.push ((1-s.d^2:ℝ):ℂ) I := by
  have he : radial 0 s.d = 1-s.d^2 := by rw [radial,s.high_eq]; ring
  rw [s.push_eq,← he]
  exact norm_deriv le_rfl (by norm_num) s.sq_lt

lemma push_norm (z : ℂ) : ‖s.push z‖ ≤ ‖z‖ + s.d := by
  have h : ‖s.push z‖^2 ≤ (s.b*‖z‖)^2 + s.d^2 := by
    rw [push,← norm_pow,tip_sq]
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_pow,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos s.b_pos,abs_of_pos s.pos]
  have h1 := mul_le_of_le_one_left (norm_nonneg z) s.b_le
  have h2 := pow_le_pow_left₀ (mul_nonneg s.b_pos.le (norm_nonneg z)) h1 2
  nlinarith [s.pos,norm_nonneg z,norm_nonneg (s.push z)]

def slit : Atlas where
  U := disk ∩ port ⁻¹' off s.d
  out := cay ∘ s.push ∘ port
  inn := cay ∘ s.pull ∘ port
  op := ContinuousOn.isOpen_inter_preimage (fun _ hz => (port_diff (port_ne hz)).continuousAt.continuousWithinAt)
    open_disk (off_open _)
  sub := inter_subset_left
  dOut := by
    intro z hz
    exact ((cay_diff (cay_ne (s.push_off (port_maps hz)).1.le)).comp z
      ((s.push_diff (port_maps hz)).comp z (port_diff (port_ne hz)))).differentiableWithinAt
  dIn := by
    intro z hz
    exact ((cay_diff (cay_ne (s.pull_upper hz.2).le)).comp z
      ((s.pull_diff hz.2).comp z (port_diff (port_ne hz.1)))).differentiableWithinAt
  outTo := by
    intro z hz
    have ho := s.push_off (port_maps hz)
    refine ⟨cay_maps ho.1,?_⟩
    change port (cay (s.push (port z))) ∈ off s.d
    rw [port_cay (cay_ne ho.1.le)]
    exact ho
  inTo := fun _ hz => cay_maps (s.pull_upper hz.2)
  left := by
    intro z hz
    simp only [Function.comp_apply,port_cay (cay_ne (s.push_off (port_maps hz)).1.le),
      s.pull_push (port_maps hz),cay_port (port_ne hz)]
  right := by
    intro z hz
    simp only [Function.comp_apply,port_cay (cay_ne (s.pull_upper hz.2).le),
      s.push_pull hz.2,cay_port (port_ne hz.1)]

lemma pole_out : s.slit.out 0 = 0 := by simp [slit,port_zero,s.push_I,cay_I]

lemma pole_deriv : deriv s.slit.out 0 = ((1-s.d^2:ℝ):ℂ) := by
  have h1 := port_diff (port_ne zero_disk)
  have h2 := cay_diff (cay_ne (z := I) (by simp))
  have he : cay ∘ port =ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [open_disk.mem_nhds zero_disk] with z hz using cay_port (port_ne hz)
  have h3 := deriv_comp 0 (show DifferentiableAt ℂ cay (port 0) by rwa [port_zero]) h1
  rw [he.deriv_eq,deriv_id,port_zero] at h3
  have h4 := s.push_deriv.comp_of_eq 0 h1.hasDerivAt port_zero.symm
  have h5 := h2.hasDerivAt.comp_of_eq 0 h4
    (by rw [Function.comp_apply,port_zero,s.push_I])
  change deriv (cay ∘ s.push ∘ port) 0 = _
  rw [h5.deriv,mul_left_comm,← h3,mul_one]

end Height

lemma cay_dist {v : ℂ} (hv : 0 ≤ v.im) : dist (cay v) 1 ≤ 2*‖v‖ := by
  have hn : 1 ≤ ‖I+v‖ := by
    have hs := im_le_norm (I+v)
    rw [Complex.add_im,I_im] at hs
    linarith
  have he : cay v - 1 = -(2*v)/(I+v) := by
    rw [cay]
    have h := cay_ne hv
    field_simp
    ring
  rw [dist_eq_norm_sub,he,norm_div,norm_neg,norm_mul,Complex.norm_ofNat]
  exact div_le_self (by positivity) hn

lemma port_dist {z : ℂ} (hz : dist z 1 < 1) : ‖port z‖ ≤ dist z 1 := by
  have h : 1 ≤ ‖1+z‖ := by
    have h1 := norm_sub_norm_le (2:ℂ) (1-z)
    rw [show (2:ℂ)-(1-z) = 1+z by ring,Complex.norm_ofNat,norm_sub_rev,← dist_eq_norm_sub] at h1
    linarith
  rw [port,norm_mul,norm_I,one_mul,norm_div,norm_sub_rev,← dist_eq_norm_sub]
  exact div_le_self dist_nonneg h

lemma upper_cap {r : ℝ} (_hr : 0 < r) {A : Atlas} (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U)
    {v : ℂ} (hv : v ∈ upper) (h : ‖v‖ < r) : cay v ∈ A.U := by
  apply hs
  exact ⟨mem_ball.mpr ((cay_dist (v := v) hv.le).trans_lt (by linarith)),cay_maps hv⟩

namespace Atlas
variable (A : Atlas)

lemma isConn : IsConnected A.U := by
  rw [← A.image_disk]
  exact (convex_ball (0:ℂ) 1).isConnected ⟨0,zero_disk⟩ |>.image _ A.dOut.continuousOn

lemma cut_conn (s : Height) {r : ℝ} (hd : s.d < r)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) :
    IsPreconnected (A.U ∩ s.slit.U) := by
  let n := disk ∩ port ⁻¹' (ball (0:ℂ) r)
  have hr := s.pos.trans hd
  have hno : IsOpen n := ContinuousOn.isOpen_inter_preimage (fun _ hz =>
    (port_diff (port_ne hz)).continuousAt.continuousWithinAt) open_disk isOpen_ball
  apply excise A.isConn.isPreconnected inter_subset_left (A.op.inter s.slit.op) hno
  · intro z hz
    have hu := A.sub hz
    have hv := port_maps hu
    by_cases h : port z ∈ off s.d
    · exact Or.inl ⟨hz,hu,h⟩
    right
    refine ⟨hu,?_⟩
    have he : (port z).re = 0 ∧ (port z).im ≤ s.d := by
      simp only [off,mem_ofPred_eq,hv,true_and,not_or,not_not,not_lt] at h
      exact h
    have hx : port z = ((port z).im:ℂ)*I := by apply Complex.ext <;> simp [he.1]
    change port z ∈ ball (0:ℂ) r
    rw [mem_ball,dist_zero_right,hx,norm_mul,norm_I,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (show 0 < (port z).im from hv),mul_one]
    exact he.2.trans_lt hd
  · have he : A.U ∩ s.slit.U ∩ n = cay '' (ball 0 r ∩ off s.d) := by
      ext z
      constructor
      · rintro ⟨⟨_,h⟩,⟨hz,h'⟩⟩
        exact ⟨port z,⟨h',h.2⟩,cay_port (port_ne hz)⟩
      rintro ⟨v,⟨hv,hv'⟩,rfl⟩
      have hm := cay_maps hv'.1
      have h : port (cay v) = v := port_cay (cay_ne hv'.1.le)
      exact ⟨⟨upper_cap hr hs hv'.1 (by simpa only [mem_ball,dist_zero_right] using hv),
        hm,show port (cay v) ∈ off s.d by rwa [h]⟩,
        hm,show port (cay v) ∈ ball (0:ℂ) r by rwa [h]⟩
    rw [he]
    exact (off_cap s.pos hd).image cay (fun _ hv =>
      (cay_diff (cay_ne hv.2.1.le)).continuousAt.continuousWithinAt)

def cutDomain (s : Height) := disk ∩ A.out ⁻¹' s.slit.U
lemma cut_open (s : Height) : IsOpen (A.cutDomain s) :=
  A.dOut.continuousOn.isOpen_inter_preimage open_disk s.slit.op
lemma cut_image (s : Height) : A.cutDomain s = A.inn '' (A.U ∩ s.slit.U) := by
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    exact ⟨A.out z,⟨A.outTo hz,hz'⟩,A.left z hz⟩
  rintro ⟨w,⟨hw,hw'⟩,rfl⟩
  exact ⟨A.inTo hw,show A.out (A.inn w) ∈ s.slit.U by rwa [A.right _ hw]⟩

lemma cut_pre (s : Height) {r : ℝ} (hd : s.d < r)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) : IsPreconnected (A.cutDomain s) := by
  rw [A.cut_image]
  exact (A.cut_conn s hd hs).image A.inn (A.dIn.continuousOn.mono inter_subset_left)

end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0
Uniformization of the inner slit and its complement.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open LandingRiemannMap
noncomputable section

lemma circ_conj {x : ℂ} (hx : x ∈ circ) : conj x ∈ circ := by
  rw [on_circ,norm_conj,on_circ.mp hx]

lemma circ_cancel {x : ℂ} (hx : x ∈ circ) (z : ℂ) : x * (conj x * z) = z := by
  rw [← mul_assoc,circle_mul hx,one_mul]

lemma circ_cancel' {x : ℂ} (hx : x ∈ circ) (z : ℂ) : conj x * (x * z) = z := by
  rw [← mul_assoc,mul_comm (conj x) x,circle_mul hx,one_mul]

lemma circ_disk {x z : ℂ} (hx : x ∈ circ) : x*z ∈ disk ↔ z ∈ disk := by
  rw [in_disk,in_disk,norm_mul,on_circ.mp hx,one_mul]

lemma one_circ : (1:ℂ) ∈ circ := by simp [circ]

lemma atlas_exists {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hs : U ⊆ disk) (hk : IsPreconnected Uᶜ) {p : ℂ} (hp : p ∈ U) :
    ∃ A : Atlas, A.U = U ∧ A.out 0 = p := by
  have he : U ≠ univ := fun h => (not_lt.mpr (le_refl (1:ℝ)))
    (by simpa using in_disk.mp (hs (show (1:ℂ) ∈ U by rw [h]; trivial)))
  have hn : ∀ w ∈ Uᶜ, ¬ Bornology.IsBounded (connectedComponentIn Uᶜ w) := by
    intro w hw
    rw [hk.connectedComponentIn hw]
    intro hb
    have hb' := (isBounded_ball.subset hs).union hb
    rw [union_compl_self] at hb'
    obtain ⟨R,hR⟩ := hb'.subset_closedBall (0:ℂ)
    have h := hR (mem_univ (((|R|+1:ℝ):ℂ)))
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < |R|+1)] at h
    linarith [le_abs_self R]
  obtain ⟨f,g,df,dg,hf,hg,hl,hr,h0⟩ := riemann_mapping_theorem ho ⟨⟨p,hp⟩,hc⟩ he hn hp
  exact ⟨⟨U,f,g,ho,hs,df,dg,hf.mapsTo,hg.mapsTo,hl,hr⟩,rfl,h0⟩

namespace Atlas
variable (A : Atlas) {x y : ℂ}

def twist (hx : x ∈ circ) (hy : y ∈ circ) : Atlas where
  U := (fun z => x*z) ⁻¹' A.U
  out := fun z => conj x * A.out (y*z)
  inn := fun z => conj y * A.inn (x*z)
  op := A.op.preimage (continuous_const.mul continuous_id)
  sub := fun _ hz => (circ_disk hx).mp (A.sub hz)
  dOut := by
    intro z hz
    exact (((A.out_diff ((circ_disk hy).mpr hz)).comp z
      ((hasDerivAt_id' z).differentiableAt.const_mul y)).const_mul (conj x)).differentiableWithinAt
  dIn := by
    intro z hz
    exact (((A.in_diff (show x*z ∈ A.U from hz)).comp z
      ((hasDerivAt_id' z).differentiableAt.const_mul x)).const_mul (conj y)).differentiableWithinAt
  outTo := by
    intro z hz
    change x*(conj x*A.out (y*z)) ∈ A.U
    rw [circ_cancel hx]
    exact A.outTo ((circ_disk hy).mpr hz)
  inTo := fun _ hz => (circ_disk (circ_conj hy)).mpr (A.inTo hz)
  left := by
    intro z hz
    rw [circ_cancel hx,A.left _ ((circ_disk hy).mpr hz),circ_cancel' hy]
  right := by
    intro z hz
    rw [circ_cancel hy,A.right _ (show x*z ∈ A.U from hz),circ_cancel' hx]

lemma twist_deriv (hx : x ∈ circ) (hy : y ∈ circ) :
    ‖deriv (A.twist hx hy).out 0‖ = ‖deriv A.out 0‖ := by
  have hd := ((A.out_diff zero_disk).hasDerivAt.comp_of_eq (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).const_mul y) (by simp)).const_mul (conj x)
  change ‖deriv (fun z => conj x*A.out (y*z)) 0‖ = _
  simp only [Function.comp_apply] at hd
  rw [hd.deriv,norm_mul,norm_conj,on_circ.mp hx,one_mul,mul_one,norm_mul,on_circ.mp hy,mul_one]

lemma normalize (h0 : A.out 0 = 0) :
    ∃ B : Atlas, B.U = A.U ∧ B.out 0 = 0 ∧
      ∃ a : ℝ, 0 < a ∧ deriv B.inn 0 = (a:ℂ) := by
  have hu : 0 ∈ A.U := h0 ▸ A.outTo zero_disk
  let a := ‖deriv A.inn 0‖
  have hn : deriv A.inn 0 ≠ 0 := by
    intro he
    have h := A.deriv_inv hu
    simp [he] at h
  have ha : 0 < a := norm_pos_iff.mpr hn
  let y := deriv A.inn 0 / (a:ℂ)
  have hy : y ∈ circ := by
    rw [on_circ,show y = _ / _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact div_self ha.ne'
  refine ⟨A.twist one_circ hy,?_,?_,a,ha,?_⟩
  · ext z
    change 1*z ∈ A.U ↔ z ∈ A.U
    rw [one_mul]
  · simp [twist,h0]
  · have hd := ((A.in_diff hu).hasDerivAt.comp_of_eq (0:ℂ)
      ((hasDerivAt_id' (0:ℂ)).const_mul (1:ℂ)) (by simp)).const_mul (conj y)
    change deriv (fun z => conj y*A.inn (1*z)) 0 = _
    simp only [Function.comp_apply] at hd
    rw [hd.deriv,one_mul,mul_one]
    have he : y*(a:ℂ) = deriv A.inn 0 := div_mul_cancel₀ _ (ofReal_ne_zero.mpr ha.ne')
    exact (congrArg (fun z => conj y*z) he.symm).trans (circ_cancel' hy (a:ℂ))

def chart (w : ℂ) := A.reflected (cay w)

lemma chart_diff {r : ℝ} (hr : 0 < r) (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U)
    {w : ℂ} (hw : 0 ≤ w.im) (hw' : ‖w‖ < r) : DifferentiableAt ℂ A.chart w := by
  have hc : DifferentiableAt ℂ A.reflected (cay w) := by
    rcases hw.eq_or_lt with ht|ht
    · have hu : cay w ∈ circ := by
        have hw1 : (w.re:ℂ) = w := by apply Complex.ext <;> simp [ht.symm]
        exact hw1 ▸ cay_real w.re
      have hv : dist (cay w) 1 < 2*r := (cay_dist hw).trans_lt (by linarith)
      apply A.cap_holo hu (show 0 < (2*r - dist (cay w) 1)/2 by linarith)
      rintro v ⟨hv',hv''⟩
      exact hs ⟨mem_ball.mpr (by linarith [mem_ball.mp hv',dist_triangle v (cay w) 1]),hv''⟩
    exact A.refl_diff_in (upper_cap hr hs ht hw')
  exact hc.comp _ (cay_diff (cay_ne hw))

lemma chart_in {r : ℝ} (hr : 0 < r) (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U)
    {w : ℂ} (hw : w ∈ upper) (hw' : ‖w‖ < r) :
    A.chart w = A.inn (cay w) := A.refl_in (upper_cap hr hs hw hw')

lemma chart_zero {r : ℝ} (hr : 0 < r) (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U)
    (hh : A.full 1 = 1) (hc : ContinuousAt A.full 1) : A.chart 0 = 1 := by
  have he : A.reflected ∘ A.full =ᶠ[𝓝[disk] 1] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Function.comp_apply,A.full_in hz,A.refl_in (A.outTo hz),A.left z hz,id_eq]
  have := circ_nb one_circ
  have h1 : ContinuousAt A.reflected (A.full 1) := by
    rw [hh]
    exact (A.cap_holo one_circ hr hs).continuousAt
  have ht := tendsto_nhds_unique ((h1.comp hc).continuousWithinAt (s := disk)).tendsto
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' he.symm)
  rw [chart,cay_zero]
  simpa only [Function.comp_apply,hh] using ht

lemma cut_compl (s : Height) {r : ℝ} (hd : s.d < r)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hh : A.chart 0 = 1) :
    (A.cutDomain s)ᶜ = diskᶜ ∪ (fun t : ℝ => A.chart (t*I)) '' Icc 0 s.d := by
  have hr := s.pos.trans hd
  ext z
  constructor
  · intro hz
    by_cases h : z ∈ disk
    · right
      let w := port (A.out z)
      have h1 := A.sub (A.outTo h)
      have hw : w ∈ upper := port_maps h1
      have hne : w ∉ off s.d := fun e => hz ⟨h,h1,e⟩
      have he : w.re = 0 ∧ w.im ≤ s.d := by
        simpa only [off,mem_ofPred_eq,hw,true_and,not_or,not_not,not_lt] using hne
      have he' : (w.im:ℂ)*I = w := by apply Complex.ext <;> simp [he.1]
      have ht : 0 < w.im := hw
      have hk : ‖w‖ < r := by
        calc
          ‖w‖ = ‖(w.im:ℂ)*I‖ := congrArg norm he'.symm
          _ = w.im := by rw [norm_mul,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_one]
          _ < r := he.2.trans_lt hd
      refine ⟨w.im,⟨ht.le,he.2⟩,?_⟩
      dsimp only
      rw [he',A.chart_in hr hs hw hk,show w = port (A.out z) from rfl,cay_port (port_ne h1),A.left _ h]
    exact Or.inl h
  rintro (h|⟨t,⟨ht,ht'⟩,rfl⟩) hz
  · exact h hz.1
  rcases ht.eq_or_lt with he|he
  · have h : A.chart ((t:ℂ)*I) ∈ disk := hz.1
    rw [← he,Complex.ofReal_zero,zero_mul,hh] at h
    exact (in_disk.mp h).ne (on_circ.mp one_circ)
  have hv : (t:ℂ)*I ∈ upper := by simpa [upper]
  have hv' : ‖(t:ℂ)*I‖ < r := by
    rw [norm_mul,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,mul_one]
    exact ht'.trans_lt hd
  have h : port (A.out (A.chart ((t:ℂ)*I))) ∈ off s.d := hz.2.2
  rw [A.chart_in hr hs hv hv',A.right _ (upper_cap hr hs hv hv'),port_cay (cay_ne hv.le)] at h
  simpa [off,not_lt.mpr ht'] using h.2

lemma cut_compl_conn (s : Height) {r : ℝ} (hd : s.d < r)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hh : A.chart 0 = 1) :
    IsPreconnected (A.cutDomain s)ᶜ := by
  rw [A.cut_compl s hd hs hh]
  apply (IsConnected.union _ (isConnected_compl_ball (0:ℂ) zero_lt_one)
    ((isConnected_Icc s.pos.le).image (fun t : ℝ => A.chart (t*I)) _)).isPreconnected
  · exact ⟨1,fun h => (in_disk.mp h).ne (on_circ.mp one_circ),
      0,⟨le_rfl,s.pos.le⟩,by simp [hh]⟩
  intro t ht
  have h1 : 0 ≤ ((t:ℂ)*I).im := by simpa using ht.1
  have h2 : ‖(t:ℂ)*I‖ < r := by
    rw [norm_mul,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_one]
    exact ht.2.trans_lt hd
  exact ((A.chart_diff (s.pos.trans hd) hs h1 h2).continuousAt.comp
    (f := fun t : ℝ => (t:ℂ)*I) (by fun_prop)).continuousWithinAt

lemma tiny {r : ℝ} (hr : 0 < r) (hr' : r < 1/64)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hp : ‖A.out 0‖ ≤ 1/2)
    {w : ℂ} (hw : w ∈ upper) (hw' : ‖w‖ < r) :
    1/2 < ‖A.inn (cay w)‖ := by
  have hk : A.K ≤ 8 := by
    unfold K
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < 1-‖A.out 0‖) 2)]
    nlinarith
  have hf : 1-‖cay w‖ ≤ dist (cay w) 1 := by
    rw [dist_comm,dist_eq_norm_sub,← norm_one (α := ℂ)]
    exact norm_sub_norm_le _ _
  have h1 : A.K*(1-‖cay w‖) ≤ 8*(1-‖cay w‖) := mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (in_disk.mp (cay_maps hw)).le)
  have h2 := A.distance_bound (upper_cap hr hs hw hw')
  nlinarith [cay_dist (v := w) hw.le,norm_nonneg (A.inn (cay w))]

lemma chart_out {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) {w : ℂ} (hw : w.im < 0) (hw' : ‖w‖ < r) :
    rev (cay w) ∈ A.U ∧ cay w ≠ 0 ∧ rev (cay w) = cay (conj w) := by
  have h1 : I-w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_I] at hw'
    linarith
  have h2 : I+w ≠ 0 := by
    intro h
    rw [show w = -I by linear_combination h,norm_neg,norm_I] at hw'
    linarith
  have he : rev (cay w) = cay (conj w) := (cay_conj h1).symm
  refine ⟨?_,div_ne_zero h1 h2,he⟩
  rw [he]
  exact upper_cap hr hs (by simpa [upper]) (by rwa [norm_conj])

lemma chart_holo {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U)
    (hn : ∀ w ∈ upper, ‖w‖ < r → A.inn (cay w) ≠ 0) :
    DifferentiableOn ℂ A.chart (ball 0 r) := by
  intro w hw
  rw [mem_ball,dist_zero_right] at hw
  apply DifferentiableAt.differentiableWithinAt
  rcases le_or_gt 0 w.im with h|h
  · exact A.chart_diff hr hs h hw
  obtain ⟨h1,h2,he⟩ := A.chart_out hr hr' hs h hw
  have h3 : A.inn (rev (cay w)) ≠ 0 := by
    rw [he]; exact hn _ (by simpa [upper]) (by rwa [norm_conj])
  have h4 : I+w ≠ 0 := by
    intro he'
    rw [show w = -I by linear_combination he',norm_neg,norm_I] at hw
    linarith
  exact (A.refl_diff_out h2 h1 h3).comp w (cay_diff h4)

lemma chart_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1/64)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hp : ‖A.out 0‖ ≤ 1/2) :
    BoundedHol A.chart 0 r 2 := by
  refine ⟨A.chart_holo hr (by linarith) hs (fun _ hw hw' =>
    norm_pos_iff.mp (lt_trans (by norm_num) (A.tiny hr hr' hs hp hw hw'))),?_⟩
  intro w hw
  rw [mem_ball,dist_zero_right] at hw
  rcases lt_trichotomy 0 w.im with h|h|h
  · rw [A.chart_in hr hs h hw]
    exact (in_disk.mp (A.inTo (upper_cap hr hs h hw))).le.trans (by norm_num)
  · have hu : cay w ∈ circ := by
      have hw1 : (w.re:ℂ) = w := by apply Complex.ext <;> simp [h.symm]
      exact hw1 ▸ cay_real w.re
    have hv : dist (cay w) 1 < 2*r := (cay_dist h.le).trans_lt (by linarith)
    have ht : ball (cay w) (2*((2*r-dist (cay w) 1)/2)) ∩ disk ⊆ A.U := by
      rintro v ⟨hv',hv''⟩
      exact hs ⟨mem_ball.mpr (by linarith [mem_ball.mp hv',dist_triangle v (cay w) 1]),hv''⟩
    rw [chart,A.cap_norm hu (by linarith) ht]
    norm_num
  obtain ⟨h1,h2,he⟩ := A.chart_out hr (by linarith) hs h hw
  rw [chart,A.refl_out h2 h1,norm_rev,he]
  have hh := A.tiny hr hr' hs hp (w := conj w) (by simpa [upper]) (by rwa [norm_conj])
  exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)

lemma inner_hull {r : ℝ} (hr : 0 < r) (hr' : r < 1/64)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hp : ‖A.out 0‖ ≤ 1/2) (hh : A.chart 0 = 1)
    (s : Height) (hd : s.d < r/32) :
    ∃ H : Hull (10/r*s.d), H.U = A.cutDomain s := by
  have hd' : s.d < r := by linarith
  have hsmall : 10/r*s.d < 1/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr]; linarith
  have hpos : 0 < 10/r*s.d := by have := s.pos; positivity
  have hcov : ∀ z ∈ disk, 10/r*s.d/2 < ‖z-1‖ → z ∈ A.cutDomain s := by
    intro z hz h
    by_contra hc
    have hn : z ∈ (A.cutDomain s)ᶜ := hc
    rw [A.cut_compl s hd' hs hh] at hn
    obtain ⟨t,ht,rfl⟩ := hn.resolve_left (not_not.mpr hz)
    have ht' : ‖(t:ℂ)*I‖ = t := by
      rw [norm_mul,norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,mul_one]
    have hv := (A.chart_bound hr hr' hs hp).change hr
      (show (t:ℂ)*I ∈ ball (0:ℂ) r by rw [mem_ball,dist_zero_right,ht']; exact ht.2.trans_lt hd')
    rw [hh,sub_zero,ht'] at hv
    dsimp only at h
    rw [div_mul_eq_mul_div] at h hv
    have hv' := (le_div_iff₀ hr).mp hv
    have ht2 : 10*s.d/r < 2*‖A.chart ((t:ℂ)*I)-1‖ := by linarith
    rw [div_lt_iff₀ hr] at ht2
    linarith [ht.2,s.pos]
  have h0 := hcov 0 zero_disk (by simpa using (show 10/r*s.d/2 < 1 by linarith))
  obtain ⟨B,hB,hb⟩ := atlas_exists (A.cut_open s) (A.cut_pre s hd' hs)
    inter_subset_left (A.cut_compl_conn s hd' hs hh) h0
  obtain ⟨B',hB',hb',a,ha,he⟩ := B.normalize hb
  refine ⟨⟨B',hpos,hsmall,hb',a,ha,he,?_⟩,hB'.trans hB⟩
  rw [hB',hB]
  exact hcov

def after {s : Height} {t : ℝ} (H : Hull t) (he : H.U = A.cutDomain s) : Atlas where
  U := disk ∩ s.slit.out ⁻¹' A.U
  out := s.slit.inn ∘ A.out ∘ H.out
  inn := H.inn ∘ A.inn ∘ s.slit.out
  op := s.slit.dOut.continuousOn.isOpen_inter_preimage open_disk A.op
  sub := inter_subset_left
  outTo := by
    intro z hz
    have hu : H.out z ∈ A.cutDomain s := he ▸ H.outTo hz
    have hv : A.out (H.out z) ∈ s.slit.U := hu.2
    refine ⟨s.slit.inTo hv,?_⟩
    change s.slit.out (s.slit.inn (A.out (H.out z))) ∈ A.U
    rw [s.slit.right _ hv]
    exact A.outTo hu.1
  inTo := by
    intro z hz
    have hv : s.slit.out z ∈ A.U := hz.2
    apply H.inTo
    rw [he]
    exact ⟨A.inTo hv,show A.out (A.inn (s.slit.out z)) ∈ s.slit.U by
      rw [A.right _ hv]; exact s.slit.outTo hz.1⟩
  dOut := by
    intro z hz
    have hu : H.out z ∈ A.cutDomain s := he ▸ H.outTo hz
    have hv : A.out (H.out z) ∈ s.slit.U := hu.2
    exact ((s.slit.in_diff hv).comp z ((A.out_diff hu.1).comp z
      (H.out_diff hz))).differentiableWithinAt
  dIn := by
    intro z hz
    have hv : s.slit.out z ∈ A.U := hz.2
    have hu : A.inn (s.slit.out z) ∈ H.U := by
      rw [he]
      exact ⟨A.inTo hv,show A.out (A.inn (s.slit.out z)) ∈ s.slit.U by
        rw [A.right _ hv]; exact s.slit.outTo hz.1⟩
    exact ((H.in_diff hu).comp z ((A.in_diff hv).comp z
      (s.slit.out_diff hz.1))).differentiableWithinAt
  left := by
    intro z hz
    have hu : H.out z ∈ A.cutDomain s := he ▸ H.outTo hz
    have hv : A.out (H.out z) ∈ s.slit.U := hu.2
    simp only [Function.comp_apply,s.slit.right _ hv,A.left _ hu.1,H.left _ hz]
  right := by
    intro z hz
    have hv : s.slit.out z ∈ A.U := hz.2
    have hu : A.inn (s.slit.out z) ∈ H.U := by
      rw [he]
      exact ⟨A.inTo hv,show A.out (A.inn (s.slit.out z)) ∈ s.slit.U by
        rw [A.right _ hv]; exact s.slit.outTo hz.1⟩
    simp only [Function.comp_apply,H.right _ hu,A.right _ hv,s.slit.left _ hz.1]

lemma after_cancel {s : Height} {t : ℝ} (H : Hull t) (he : H.U = A.cutDomain s)
    {z : ℂ} (hz : z ∈ disk) :
    s.slit.out ((A.after H he).out z) = A.out (H.out z) := by
  have hu : H.out z ∈ A.cutDomain s := he ▸ H.outTo hz
  exact s.slit.right _ hu.2

lemma after_diff {r : ℝ} (hr : 0 < r) (hr' : r < 1/64)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hp : ‖A.out 0‖ ≤ 1/2)
    {s : Height} (hd : s.d < r/32) {t : ℝ} (H : Hull t) (he : H.U = A.cutDomain s) :
    DifferentiableOn ℂ (A.after H he).chart (ball 0 (r/8)) := by
  have hb : ball (1:ℂ) (2*(r/8)) ∩ disk ⊆ (A.after H he).U := by
    rintro z ⟨hz,hz'⟩
    refine ⟨hz',?_⟩
    have h1 := port_dist (lt_trans (mem_ball.mp hz) (by linarith))
    exact upper_cap hr hs (s.push_off (port_maps hz')).1
      (by simp only [Function.comp_apply]; linarith [mem_ball.mp hz,s.push_norm (port z)])
  apply (A.after H he).chart_holo (by positivity) (by linarith) hb
  intro w hw hw' hz
  have hw1 : ‖s.push w‖ < r := by linarith [s.push_norm w]
  have hc : s.slit.out (cay w) = cay (s.push w) := by
    change cay (s.push (port (cay w))) = _
    rw [port_cay (cay_ne hw.le)]
  have h1 := (A.after H he).right _ (upper_cap (by positivity) hb hw hw')
  rw [hz] at h1
  have h2 := A.after_cancel H he zero_disk
  rw [h1,hc,H.center] at h2
  have h3 := cay_dist (v := s.push w) (s.push_off hw).1.le
  rw [h2,dist_comm,dist_eq_norm_sub] at h3
  linarith [norm_sub_norm_le (1:ℂ) (A.out 0),norm_one (α := ℂ)]

lemma full_bound {a R : ℝ} (ha : 0 < a) (hn : A.Omits a) (hR : 0 < R)
    (hR' : R < 1) (hf : ∀ y ∈ circ, dist y 1 < 8*R → Free A.out y) :
    BoundedHol A.full 1 R (1/a) := by
  obtain ⟨hd,ht⟩ := A.full_holo ha hn hR hR' hf
  refine ⟨hd,?_⟩
  intro z hz
  have ha' := (hn 0 zero_disk).trans_lt (in_disk.mp (A.sub (A.outTo zero_disk)))
  rcases le_or_gt ‖z‖ 1 with h|h
  · apply le_trans _ ((one_le_div ha).mpr ha'.le)
    rcases h.eq_or_lt with h|h
    · exact ((ht z hz).2.mpr h).le
    exact ((ht z hz).1.mpr h).le
  rw [A.full_out h,norm_rev,one_div]
  exact (inv_anti₀ ha (hn _ (in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h))))

lemma chart_lower {r R L : ℝ} (hr : 0 < r) (hr' : r < 1/64)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hR : 0 < R) (hL : 0 < L)
    (hb : BoundedHol A.full 1 R L) (hh : A.full 1 = 1) :
    R/(2*L) ≤ ‖deriv A.chart 0‖ := by
  have hc := A.chart_diff hr hs (w := 0) (by simp) (by simpa)
  have h0 := A.chart_zero hr hs hh
    (hb.diff.differentiableAt (ball_mem_nhds 1 hR)).continuousAt
  let f : ℝ → ℂ := fun t => t*I
  have ht : Tendsto f (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hb' : Continuous f := by unfold f; fun_prop
      simpa [f] using (hb'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne') I_ne_zero
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have ha : Tendsto (fun t => A.chart (f t)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [h0, Function.comp_def] using hc.continuousAt.tendsto.comp hf
  apply ge_of_tendsto ((hc.hasDerivAt.tendsto_slope.comp ht).norm)
  filter_upwards [ha.eventually (ball_mem_nhds 1 hR), hf.eventually (ball_mem_nhds 0 hr),
    self_mem_nhdsWithin] with t ht1 ht2 ht0
  have hu : f t ∈ upper := by simpa [f,upper] using (mem_Ioi.mp ht0)
  have ht3 : 0 < ‖f t‖ := by simpa [f] using (mem_Ioi.mp ht0).ne'
  have ht4 : ‖f t‖ < r := by simpa [mem_ball] using ht2
  have he := hb.change hR ht1
  have hv := upper_cap hr hs hu ht4
  have hh' : A.full (A.chart (f t)) = cay (f t) := by
    rw [A.chart_in hr hs hu ht4,A.full_in (A.inTo hv),A.right _ hv]
  change R/(2*L) ≤ ‖slope A.chart 0 (f t)‖
  rw [slope_def_field,norm_div,h0,sub_zero,div_le_div_iff₀ (by positivity) ht3]
  rw [hh',hh] at he
  have h1 : ‖f t‖ ≤ ‖cay (f t)-1‖ := by
    have hn := cay_ne (z := f t) hu.le
    have hx : cay (f t)-1 = -(2*f t)/(I+f t) := by rw [cay]; field_simp; ring
    rw [hx,norm_div,norm_neg,norm_mul (2:ℂ) (f t),Complex.norm_ofNat,le_div_iff₀ (norm_pos_iff.mpr hn)]
    have h2 := norm_add_le I (f t)
    rw [norm_I] at h2
    nlinarith
  rw [div_mul_eq_mul_div] at he
  nlinarith [(le_div_iff₀ hR).mp (h1.trans he)]

end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Outer and inner normalizations of one short slit. The square root away
from the slit is represented using the branch near one. The regularity
of the new coordinate at zero forces cancellation of the pole.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def radical (d : ℝ) (v : ℂ) := 1-(d:ℂ)^2*(1+v^2)/v^2
def bend (d : ℝ) (v : ℂ) := v * Complex.sqrt (radical d v)

lemma bend_square {v : ℂ} (hv : v ≠ 0) (d : ℝ) :
    (bend d v)^2 = v^2-(d:ℂ)^2*(1+v^2) := by
  rw [bend,mul_pow,sqrt_sq,radical]
  field_simp

lemma bend_analytic {v : ℂ} {d : ℝ} (hv : v ≠ 0) (hr : radical d v ∈ slitPlane) :
    AnalyticAt ℂ (bend d) v := by
  have hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ (radical d) z :=
    fun z hz => by unfold radical; fun_prop (disch := positivity)
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds hv,(hd _ hv).continuousAt.eventually (isOpen_slitPlane.mem_nhds hr)]
    with z hz hz'
  exact (hasDerivAt_id' z).differentiableAt.mul
    ((Complex.hasDerivAt_sqrt hz').differentiableAt.comp z (hd _ hz))

variable {ι : Type*} {l : Filter ι} {d : ι → ℝ} {w : ι → ℂ} {v : ℂ}

lemma radical_limit (h : Tendsto d l (𝓝 0)) (hw : Tendsto w l (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun i => radical (d i) (w i)) l (𝓝 1) := by
  have ht := (((h.ofReal.pow 2).mul ((hw.pow 2).const_add 1)).div (hw.pow 2)
    (pow_ne_zero 2 hv)).const_sub 1
  simpa [radical,Pi.div_def] using ht

lemma bend_limit (h : Tendsto d l (𝓝 0)) (hw : Tendsto w l (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun i => bend (d i) (w i)) l (𝓝 v) := by
  have hs := (continuousAt_sqrt (z := 1) (Or.inl (by simp))).tendsto.comp (radical_limit h hw hv)
  simpa [bend,Function.comp_def] using hw.mul hs

lemma bend_quotient (h : Tendsto d l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < d i)
    (hw : Tendsto w l (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun i => (bend (d i) (w i)-w i)/(d i:ℂ)^2) l (𝓝 (-(1+v^2)/(v+v))) := by
  have hv' : v+v ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hv
  have ht := (bend_limit h hw hv).add hw
  apply (((hw.pow 2).const_add 1).neg.div ht hv').congr'
  filter_upwards [hp,hw.eventually_ne hv,ht.eventually_ne hv'] with i hi hn hn'
  have hd : (d i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
  change -(1+w i^2)/(bend (d i) (w i)+w i) = _
  rw [div_eq_div_iff hn' (pow_ne_zero 2 hd)]
  linear_combination -bend_square hn (d i)

lemma refl_exp_limit {C : ℝ} {A : ∀ i, Hull (C*d i)} {b : ℂ}
    (h : Tendsto d l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < d i)
    (hw : Tendsto w l (𝓝 v)) (hv : v ≠ 1)
    (ht : Tendsto (fun i => ((A i).tau:ℂ)/(d i:ℂ)^2) l (𝓝 b)) :
    Tendsto (fun i => ((A i).reflected (w i)-w i)/(d i:ℂ)^2) l
      (𝓝 (v*(b*((1+v)/(1-v))))) := by
  let L := ‖(1-v)⁻¹‖+1
  have hn := sub_ne_zero.mpr (Ne.symm hv)
  have he : ∀ᶠ i in l, ‖(1-w i)⁻¹‖ ≤ L := by
    filter_upwards [((hw.const_sub 1).inv₀ hn).norm.eventually
      (gt_mem_nhds (show ‖(1-v)⁻¹‖ < L by unfold L; linarith))] with i hi using le_of_lt hi
  have hs : ∀ᶠ i in l, C*d i*L < 1/2 := by
    have hd : Tendsto (fun i => C*d i*L) l (𝓝 0) := by simpa using (h.const_mul C).mul_const L
    exact hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have herr : Tendsto (fun i =>
      ((A i).F (w i)-(1+((A i).tau:ℂ)*((1+w i)/(1-w i)))) / (d i:ℂ)^2) l (𝓝 0) := by
    have hd : Tendsto (fun i => ((144+48*L)*(1+L)*C^3)*d i) l (𝓝 0) :=
      by simpa using h.const_mul ((144+48*L)*(1+L)*C^3)
    apply squeeze_zero_norm' _ hd
    filter_upwards [he,hs,hp,hw.eventually_ne hv] with i hi hi' hdi hne
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hdi,
      div_le_iff₀ (by positivity)]
    apply ((A i).expansion hne hi hi').trans
    exact le_of_eq (by ring)
  have ha := hw.mul ((ht.mul ((hw.const_add 1).div (hw.const_sub 1) hn)).add herr)
  rw [add_zero] at ha
  apply ha.congr'
  filter_upwards [hp] with i hi
  have hx : w i*(A i).F (w i) = (A i).reflected (w i) := by
    have h1 := slope_difference_zero (A i).reflected (w i)
    rwa [(A i).refl_in (A i).zero_mem,(A i).at_zero,sub_zero] at h1
  simp only [Pi.div_apply]
  rw [← hx]
  ring

structure TwoCharts (R M m C : ℝ) where
  d : ℝ
  pos : 0 < d
  A : Hull (C*d)
  Z : ℂ → ℂ
  Q : ℂ → ℂ
  one : Z 0 = 1
  zBound : BoundedHol Z 0 (4*R) M
  low : ∀ w ∈ ball (0:ℂ) (2*R), m ≤ ‖dslope Z 0 w‖
  qDiff : DifferentiableOn ℂ Q (ball 0 (2*R))
  eq : ∀ w ∈ sphere (0:ℂ) R, Q w = A.reflected (Z (bend d w))

namespace TwoCharts
variable {R M m C : ℝ} (p : TwoCharts R M m C)

def q := (p.A.tau:ℂ)/(p.d:ℂ)^2
def V (w : ℂ) := w*((p.Q w-p.Z w)/(p.d:ℂ)^2) + (1+w^2)*deriv p.Z w/2
  + p.q * (p.Z w*(1+p.Z w)/dslope p.Z 0 w)

lemma q_bound : ‖p.q‖ ≤ 12*C^2 := by
  have hp := p.pos
  rw [q,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg p.A.tau_nonneg,abs_of_pos hp,div_le_iff₀ (by positivity)]
  nlinarith [p.A.tau_le]

lemma V_diff (hr : 0 < R) (hm : 0 < m) : DifferentiableOn ℂ p.V (ball 0 (2*R)) := by
  have hz : DifferentiableOn ℂ p.Z (ball 0 (2*R)) :=
    p.zBound.diff.mono (ball_subset_ball (by linarith))
  have hd := hz.deriv isOpen_ball
  have hs := (differentiableOn_dslope (ball_mem_nhds 0 (by positivity : 0 < 2*R))).mpr hz
  have hn : ∀ w ∈ ball (0:ℂ) (2*R), dslope p.Z 0 w ≠ 0 :=
    fun _ hw => norm_pos_iff.mp (hm.trans_le (p.low _ hw))
  have hp := p.d
  have hq := p.qDiff
  unfold V
  fun_prop (disch := exact hn)

variable {u : Ultrafilter ι} {P : ι → TwoCharts R M m C}

lemma V_limit_sphere (hr : 0 < R) (hm : 0 < m)
    (h : Tendsto (fun i => (P i).d) u (𝓝 0))
    (hw : ∀ᶠ i in (u : Filter ι), w i ∈ sphere 0 R) :
    Tendsto (fun i => (P i).V (w i)) u (𝓝 0) := by
  obtain ⟨v,hv,hvw⟩ := compact_limit (isCompact_sphere 0 R) hw
  rw [mem_sphere,dist_zero_right] at hv
  have hn := norm_pos_iff.mp (hr.trans_eq hv.symm)
  have hb := bend_limit h hvw hn
  have hp : ∀ᶠ i in (u : Filter ι), 0 < (P i).d := Eventually.of_forall (fun i => (P i).pos)
  have hq := bend_quotient h hp hvw hn
  have hR : 0 < 2*R := by positivity
  have hsub : ∀ᶠ i in (u : Filter ι), BoundedHol (P i).Z (w i) (2*R) M := by
    filter_upwards [hw] with i hi
    apply (P i).zBound.mono
    intro v hv
    rw [mem_sphere] at hi
    rw [mem_ball] at hv ⊢
    linarith [dist_triangle v (w i) 0]
  obtain ⟨z,hz⟩ := bounded_limit (u := u) (f := fun i => (P i).Z (w i))
    (hsub.mono fun _ h' => h'.value hR)
  obtain ⟨a,ha⟩ := bounded_limit (u := u) (f := fun i => deriv (P i).Z (w i))
    (hsub.mono fun _ h' => h'.deriv_bound hR)
  obtain ⟨t,ht⟩ := bounded_limit (u := u) (f := fun i => (P i).q)
    (Eventually.of_forall fun i => (P i).q_bound)
  have hne : z ≠ 1 := by
    have hu : R*m ≤ ‖z-1‖ := by
      apply ge_of_tendsto (hz.sub_const 1).norm
      filter_upwards [hw] with i hi
      have hh := (P i).low (w i) (sphere_subset_ball (by linarith : R < 2*R) hi)
      rw [← (P i).one,← slope_difference_zero,norm_mul,
        show ‖w i‖ = R by simpa only [mem_sphere,dist_zero_right] using hi]
      exact mul_le_mul_of_nonneg_left hh hr.le
    exact sub_ne_zero.mp (norm_pos_iff.mp ((mul_pos hr hm).trans_le hu))
  have htb : Tendsto (fun i => bend (P i).d (w i) - w i) u (𝓝 0) := by simpa using hb.sub hvw
  have hz' := (bounded_shift hR hsub htb).add hz
  simp only [sub_add_cancel,zero_add] at hz'
  have ha' := (slope_shift hR hsub htb).add ha
  simp only [sub_add_cancel,zero_add] at ha'
  have h1 := refl_exp_limit (A := fun i => (P i).A) h hp hz' hne ht
  have h2 := hq.mul ha'
  have h3 : Tendsto (fun i => dslope (P i).Z 0 (w i)) u (𝓝 ((z-1)/v)) := by
    apply ((hz.sub_const 1).div hvw hn).congr'
    filter_upwards [hvw.eventually_ne hn] with i hi
    rw [Pi.div_apply,div_eq_iff hi,mul_comm,slope_difference_zero,(P i).one]
  have h4 := ((hvw.mul (h1.add h2)).add
    ((((hvw.pow 2).const_add 1).mul ha).div_const 2)).add
      (ht.mul ((hz.mul (hz.const_add 1)).div h3 (div_ne_zero (sub_ne_zero.mpr hne) hn)))
  have he : v * (z*(t*((1+z)/(1-z))) + (-(1+v^2)/(v+v))*a) + (1+v^2)*a/2 +
      t*(z*(1+z)/((z-1)/v)) = 0 := by
    have hnv : v+v ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hn
    have h1' := sub_ne_zero.mpr hne
    have h2' := sub_ne_zero.mpr (Ne.symm hne)
    field_simp
    ring
  rw [he] at h4
  apply h4.congr'
  filter_upwards [hw] with i hi
  simp only [Pi.div_apply,V,(P i).eq _ hi ,
    div_mul_eq_mul_div]
  have hsd := slope_difference (P i).Z (w i) (bend (P i).d (w i))
  rw [hsd]
  ring

lemma V_limit (hr : 0 < R) (hm : 0 < m)
    (h : Tendsto (fun i => (P i).d) u (𝓝 0)) (hw : Tendsto w u (𝓝 0)) :
    Tendsto (fun i => (P i).V 0) u (𝓝 0) ∧
      Tendsto (fun i => dslope (P i).V 0 (w i)) u (𝓝 0) :=
  sphere_limit (f := fun i => (P i).V) hr (by linarith : R < 2*R)
    (Eventually.of_forall fun i => (P i).V_diff hr hm)
    (fun _ hv => V_limit_sphere hr hm h hv) hw

lemma V_zero (hn : deriv p.Z 0 ≠ 0) :
    p.q = p.V 0 * deriv p.Z 0/2 - (deriv p.Z 0)^2/4 := by
  rw [V,dslope_same,p.one]
  field_simp
  ring

lemma V_shift {z : ℂ} (hz : z ≠ 0) (hn : deriv p.Z 0 ≠ 0)
    (hs : dslope p.Z 0 z ≠ 0) :
    (p.Q z-p.Z z)/(p.d:ℂ)^2 =
      dslope p.V 0 z - (dslope (deriv p.Z) 0 z + z*deriv p.Z z)/2 -
      p.q*(p.Z z+2-2*dslope (dslope p.Z 0) 0 z/(dslope p.Z 0 z * deriv p.Z 0)) := by
  have hs1 := slope_difference_zero p.Z z
  rw [p.one] at hs1
  have he : p.Z z*(1+p.Z z)/dslope p.Z 0 z - 2 / deriv p.Z 0 =
      z * (p.Z z+2-2*dslope (dslope p.Z 0) 0 z / (dslope p.Z 0 z * deriv p.Z 0)) := by
    have ht := slope_difference_zero (dslope p.Z 0) z
    rw [dslope_same] at ht
    rw [mul_sub,← mul_div_assoc,show z*(2*dslope (dslope p.Z 0) 0 z) =
        2*(dslope p.Z 0 z-deriv p.Z 0) by linear_combination 2*ht]
    field_simp
    linear_combination -(p.Z z+2)*deriv p.Z 0*hs1
  apply mul_left_cancel₀ hz
  rw [mul_sub,mul_sub,slope_difference_zero,← mul_div_assoc z (_+_) 2,mul_add,
    slope_difference_zero,mul_left_comm z p.q,← he]
  simp only [V,p.one,dslope_same,zero_mul,one_add_one_eq_two,one_mul]
  ring

lemma deriv_ne (hr : 0 < R) (hm : 0 < m) : deriv p.Z 0 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [← dslope_same]
  exact hm.trans_le (p.low 0 (mem_ball_self (by positivity)))

lemma deriv_limit (hr : 0 < R) (P : ι → TwoCharts R M m C) (u : Ultrafilter ι) :
    ∃ a : ℂ, Tendsto (fun i => deriv (P i).Z 0) u (𝓝 a) ∧ m ≤ ‖a‖ := by
  obtain ⟨a,ha⟩ := bounded_limit (u := u) (f := fun i => deriv (P i).Z 0)
    (Eventually.of_forall fun i => (P i).zBound.deriv_bound (by positivity))
  refine ⟨a,ha,ge_of_tendsto ha.norm (Eventually.of_forall fun i => ?_)⟩
  rw [← dslope_same]
  exact (P i).low 0 (mem_ball_self (by positivity))

lemma q_limit {a : ℂ} (hr : 0 < R) (hm : 0 < m)
    (h : Tendsto (fun i => (P i).d) u (𝓝 0))
    (ha : Tendsto (fun i => deriv (P i).Z 0) u (𝓝 a)) :
    Tendsto (fun i => (P i).q) u (𝓝 (-(a^2)/4)) := by
  have ht := (V_limit (w := fun _ => 0) hr hm h tendsto_const_nhds).1
  have h1 := ((ht.mul ha).div_const 2).sub ((ha.pow 2).div_const 4)
  rw [zero_mul,zero_div,zero_sub] at h1
  rw [neg_div]
  apply h1.congr'
  exact Eventually.of_forall (fun i => ((P i).V_zero ((P i).deriv_ne hr hm)).symm)

lemma shift_limit {a b : ℂ} (hr : 0 < R) (hm : 0 < m)
    (h : Tendsto (fun i => (P i).d) u (𝓝 0))
    (ha : Tendsto (fun i => deriv (P i).Z 0) u (𝓝 a)) (han : a ≠ 0)
    (hb : Tendsto (fun i => deriv (dslope (P i).Z 0) 0) u (𝓝 b))
    (hw : Tendsto w u (𝓝 0)) (hn : ∀ᶠ i in (u : Filter ι), w i ≠ 0) :
    Tendsto (fun i => ((P i).Q (w i)-(P i).Z (w i))/((P i).d:ℂ)^2) u
      (𝓝 (3*a^2/4-3*b/2)) := by
  have hr' : 0 < 4*R := by positivity
  have hr2 : 0 < 4*R/2 := by positivity
  have hz := Eventually.of_forall (f := (u : Filter ι)) fun i => (P i).zBound
  have h0 := bounded_arg hr' hz
    (show Tendsto (fun i => (P i).Z 0) u (𝓝 1) by simp [TwoCharts.one]) hw
  have h1 := slope_arg hr' hz ha hw
  have h2 := slope_arg (f := fun i => dslope (P i).Z 0) hr'
    (hz.mono fun _ hi => hi.slope hr') hb hw
  have hd1 := bounded_arg (f := fun i => deriv (P i).Z) hr2
    (hz.mono fun _ hi => hi.derivative hr') ha hw
  have hd2' : Tendsto (fun i => deriv (deriv (P i).Z) 0) u (𝓝 (2*b)) := by
    apply (hb.const_mul 2).congr'
    exact Eventually.of_forall fun i => (slope_two _ hr' (P i).zBound.diff).symm
  have hd2 := slope_arg (f := fun i => deriv (P i).Z) hr2
    (hz.mono fun _ hi => hi.derivative hr') hd2' hw
  have ht := (V_limit hr hm h hw).2
  have hq := q_limit hr hm h ha
  have hh := (ht.sub ((hd2.add (hw.mul hd1)).div_const 2)).sub
    (hq.mul ((h0.add_const 2).sub ((h2.const_mul 2).div (h1.mul ha) (mul_ne_zero han han))))
  have he : 0-(2*b+0*a)/2 - (-(a^2)/4)*(1+2-2*b/(a*a)) = 3*a^2/4-3*b/2 := by
    field_simp; ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [hn,hw.eventually (ball_mem_nhds 0 (by positivity : 0 < 2*R))] with i hi hi'
  exact ((P i).V_shift hi ((P i).deriv_ne hr hm) (norm_pos_iff.mp
    (hm.trans_le ((P i).low _ hi')))).symm

lemma lift_limit {a k : ℂ} (hr : 0 < R) (hm : 0 < m)
    (h : Tendsto (fun i => (P i).d) u (𝓝 0))
    (ha : Tendsto (fun i => deriv (P i).Z 0) u (𝓝 a)) (han : a ≠ 0)
    (hw : Tendsto w u (𝓝 0)) (hn : ∀ᶠ i in (u : Filter ι), w i ≠ 0)
    (hk : Tendsto (fun i => w i/((P i).d:ℂ)) u (𝓝 k)) (hk' : k^2 = 3/2) :
    Tendsto (fun i => ((P i).Q (w i)-1-deriv (P i).Z 0*w i)/((P i).d:ℂ)^2) u
      (𝓝 (3*a^2/4)) := by
  have hr' : 0 < 4*R := by positivity
  obtain ⟨b,hb⟩ := bounded_limit (u := u) (f := fun i => deriv (dslope (P i).Z 0) 0)
    (Eventually.of_forall fun i => ((P i).zBound.slope hr').deriv_bound hr')
  have hs := shift_limit hr hm h ha han hb hw hn
  have ht := slope_arg (f := fun i => dslope (P i).Z 0) hr'
    (Eventually.of_forall fun i => (P i).zBound.slope hr') hb hw
  have he := hs.add ((hk.pow 2).mul ht)
  rw [hk',show 3*a^2/4-3*b/2+3/2*b = 3*a^2/4 by ring] at he
  apply he.congr'
  apply Eventually.of_forall
  intro i
  have hZ := two_terms (P i).Z (w i)
  rw [(P i).one] at hZ
  dsimp only
  rw [hZ]
  ring

lemma port_limit {a k : ℂ} (hr : 0 < R) (hm : 0 < m)
    (h : Tendsto (fun i => (P i).d) u (𝓝 0))
    (ha : Tendsto (fun i => deriv (P i).Z 0) u (𝓝 a)) (han : a ≠ 0)
    (hw : Tendsto w u (𝓝 0)) (hn : ∀ᶠ i in (u : Filter ι), w i ≠ 0)
    (hk : Tendsto (fun i => w i/((P i).d:ℂ)) u (𝓝 k)) (hk' : k^2 = 3/2) :
    Tendsto (fun i => (port ((P i).Q (w i)) + I*deriv (P i).Z 0*w i/2) /
        ((P i).d:ℂ)^2) u (𝓝 0) := by
  have h1 := lift_limit hr hm h ha han hw hn hk hk'
  have h2 : Tendsto (fun i => ((P i).Q (w i)-1)/((P i).d:ℂ)) u (𝓝 (a*k)) := by
    have ht := (h1.mul h.ofReal).add (ha.mul hk)
    rw [Complex.ofReal_zero,mul_zero,zero_add] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro i
    have hd := Complex.ofReal_ne_zero.mpr (P i).pos.ne'
    field_simp
    ring
  have h3 : Tendsto (fun i => 1+(P i).Q (w i)) u (𝓝 (1+1)) := by
    have ht := ((h2.mul h.ofReal).add_const 1).const_add 1
    rw [Complex.ofReal_zero,mul_zero,zero_add] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro i
    have hd := Complex.ofReal_ne_zero.mpr (P i).pos.ne'
    dsimp only
    rw [div_mul_cancel₀ _ hd,sub_add_cancel]
  have h4 := ((((ha.mul hk).mul h2).div_const 2).sub h1).const_mul I
  have hx : a*k*(a*k)/2-3*a^2/4 = 0 := by linear_combination a^2/2*hk'
  rw [hx,mul_zero] at h4
  have ht := h4.div h3 (by norm_num : (1:ℂ)+1 ≠ 0)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [h3.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)] with i hi
  simp only [Pi.div_apply,port]
  have hd := Complex.ofReal_ne_zero.mpr (P i).pos.ne'
  field_simp
  ring

end TwoCharts
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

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

def Ready (R d : ℝ) := ∀ v ∈ sphere (0:ℂ) R, radical d v ∈ slitPlane ∧ ‖bend d v-v‖ < R/2

lemma ready_small {R : ℝ} (hr : 0 < R) : ∀ᶠ d in 𝓝 (0:ℝ), Ready R d := by
  apply transfer_ultra
  intro u hu
  unfold Ready
  apply ultra_forall
  intro w hw
  obtain ⟨v,hv,ht⟩ := compact_limit (isCompact_sphere 0 R) hw
  rw [mem_sphere,dist_zero_right] at hv
  have hn := norm_pos_iff.mp (hr.trans_eq hv.symm)
  have hd : Tendsto (fun d : ℝ => d) u (𝓝 0) := tendsto_id.mono_left hu
  have he := (radical_limit hd ht hn).eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  have hh := (bend_limit hd ht hn).sub ht
  rw [sub_self] at hh
  exact he.and (ev_norm_lt hh (by simpa using half_pos hr))

lemma push_bend (s : Height) {v : ℂ} (hv : v ∈ upper) (hh : bend s.d v ∈ upper) :
    s.push v = bend s.d v := by
  have hn : v ≠ 0 := by intro h; rw [h] at hv; simp [upper] at hv
  have he : (s.b:ℂ)^2 = 1-(s.d:ℂ)^2 := by exact_mod_cast s.b_eq
  apply unique_upper (s.push_off hv).1 hh
  rw [Height.push,bend_square hn,tip_sq,mul_pow,he]
  ring

structure Window where
  R : ℝ
  Rpos : 0 < R
  Rlt : R < 1
  a : ℝ
  apos : 0 < a
  T : ℝ
  Tpos : 0 < T
  Tlt : 2*T < (R/128)/8
  m : ℝ
  mpos : 0 < m
  mlt : m + (2*(2*2/(R/128))/(R/128))*(2*T) ≤ R/(2*(1/a))

lemma window_exists {R a : ℝ} (hr : 0 < R) (hr' : R < 1) (ha : 0 < a) :
    ∃ W : Window, W.R = R ∧ W.a = a := by
  let M := R/(2*(1/a))
  let K := 2*(2*2/(R/128))/(R/128)
  have hm : 0 < M := by unfold M; positivity
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨T,ht,ht'⟩ := exists_between (show 0 < min (R/4096) (M/(4*K)) by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht'
  rw [lt_div_iff₀ (by positivity : 0 < 4*K)] at h2
  refine ⟨⟨R,hr,hr',a,ha,T,ht,by linarith,M/2,half_pos hm,?_⟩,rfl,rfl⟩
  change M/2+K*(2*T) ≤ M
  linarith

namespace Window
variable (W : Window)
def r := W.R/128
def C := 10/W.r
lemma rpos : 0 < W.r := by unfold r; have := W.Rpos; positivity
lemma rlt : W.r < 1/64 := by unfold r; linarith [W.Rlt]
lemma Cpos : 0 < W.C := div_pos (by norm_num) W.rpos
lemma Tsmall : 2*W.T < W.r/8 := W.Tlt

structure Mark (W : Window) (A : Atlas) : Prop where
  omits : A.Omits W.a
  free : ∀ z ∈ circ, dist z 1 < 8*W.R → Free A.out z
  tip : A.full 1 = 1
  pole : ‖A.out 0‖ ≤ 1/2

structure Small (W : Window) (d : ℝ) : Prop where
  lt : d < W.r/32
  ready : Ready W.T d
  sep : W.C*d < (W.T/2)*W.m

lemma small : ∀ᶠ d in 𝓝 (0:ℝ), W.Small d := by
  have hr := W.rpos
  have ht := W.Tpos
  have hm := W.mpos
  have hc : Continuous (fun t : ℝ => W.C*t) := by fun_prop
  have he : ∀ᶠ d in 𝓝 (0:ℝ), W.C*d < W.T/2*W.m :=
    hc.continuousAt.eventually (gt_mem_nhds (by rw [mul_zero]; positivity : W.C*0 < W.T/2*W.m))
  filter_upwards [gt_mem_nhds (by positivity : (0:ℝ) < W.r/32),ready_small ht,he]
    with d hd he' hd' using ⟨hd,he',hd'⟩

namespace Mark
variable {W : Window} {A : Atlas} (h : W.Mark A)
include h

lemma cap : ball (1:ℂ) (2*W.r) ∩ disk ⊆ A.U := by
  apply Subset.trans _ (A.outer_cap W.apos h.omits W.Rpos W.Rlt h.free h.tip h.pole)
  exact inter_subset_inter (ball_subset_ball (by unfold r; linarith [W.Rpos])) (Subset.refl _)

lemma full : BoundedHol A.full 1 W.R (1/W.a) :=
  A.full_bound W.apos h.omits W.Rpos W.Rlt h.free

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

end Mark
end Window
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
