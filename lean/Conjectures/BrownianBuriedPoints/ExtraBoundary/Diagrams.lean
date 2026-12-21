import Conjectures.BrownianBuriedPoints.ExtraBoundary.Calculus

-- SPDX-License-Identifier: Apache-2.0

section
/-! Realization of a marked configuration by a disk domain. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

structure Position (A : Atlas) (Y y b : ℝ) : Prop where
  site : A.Site (point Y)
  image : A.reflected (point Y) = point y
  jac : A.J (point Y) = b

structure Frame (A : Atlas) (Y V : ℝ) (m : Marks) : Prop where
  pin : A.Pin
  second : Position A Y m.y m.b
  third : Position A V m.v m.g
  innerRadius : A.innerRadius = m.R
  jac : A.J 1 = m.a
  ord : m.v < m.y
  before : m.y < m.p
  ends : m.p ≤ m.q
  block : label A m.q (-m.p)

variable {A : Atlas} {Y V y b : ℝ} {m : Marks}

lemma Frame.proper (h : Frame A Y V m) : Proper m :=
  ⟨h.innerRadius ▸ (zero_lt_one.trans_le h.pin.center.rad_ge),
    h.jac ▸ h.pin.site.positive h.pin.center,
    h.second.jac ▸ h.second.site.positive h.pin.center,
    h.third.jac ▸ h.third.site.positive h.pin.center,h.ord,h.before,h.ends⟩

lemma twist_cancel {e x : ℝ} (h : 0 < 1+x*e) :
    cay (e:ℂ)*point (tilt e x) = point x := by
  rw [← twist_point h,circ_cancel (cay_real e)]

lemma Position.rotateSites (h : Position A Y y b) {e t : ℝ}
    (ht : 0 < 1+Y*t) (he : 0 < 1+y*e) :
    Position (A.twist (cay_real t) (cay_real e)) (tilt t Y) (tilt e y) b := by
  have hs : A.Site (cay (t:ℂ)*point (tilt t Y)) := by rw [twist_cancel ht]; exact h.site
  obtain ⟨hu,hv,hw⟩ := Atlas.rotateSites (cay_real t) (cay_real e) (point_mem _) hs
  exact ⟨hu,by rw [hv,twist_cancel ht,h.image,twist_point he], by rw [hw,twist_cancel ht,h.jac]⟩

def coordMove (A : Atlas) (x : ℝ) := coord (A.reflected (point x))

variable {s : Height} {r : ℝ} {H : Hull r}

lemma Position.slide (h : Position A Y y b) (hc : A.Centered)
    (he : H.U = A.cutDomain s) (hg : s.slit.Site (point Y)) (hh : H.toAtlas.Site (point y))
    (hn : s.slit.reflected (point Y) ≠ 1) (hn' : H.reflected (point y) ≠ 1) :
    Position (A.after H he) (coordMove s.slit Y) (coordMove H.toAtlas y)
      (passive H.toAtlas s.slit y Y b) := by
  have hu := Atlas.after_site he h.site hg (by rw [h.image]; exact hh)
  rw [h.image,h.jac] at hu
  unfold coordMove
  rw [← point_coord hg.image hn,← point_coord hh.image hn'] at hu
  refine ⟨hu.1,hu.2.1,?_⟩
  have hb := h.jac ▸ h.site.positive hc
  have hp := hh.positive (show H.toAtlas.Centered from H.center)
  have ht := hg.positive (show s.slit.Centered from s.pole_out)
  change _ = Real.exp (Real.log b + Real.log (H.toAtlas.J (point y)) -
    Real.log (s.slit.J (point Y)))
  rw [Real.exp_sub,Real.exp_add,Real.exp_log hb,Real.exp_log hp,Real.exp_log ht,
    eq_div_iff ht.ne',mul_comm b]
  exact hu.2.2

lemma Atlas.pin_turn {t : ℝ} (hc : A.Centered) (ht : A.Site (cay t))
    (hn : 1+A.chart t ≠ 0) :
    let e := (A.half t).re
    let B := A.twist (cay_real t) (cay_real e)
    B.Pin ∧ B.J 1 = Real.exp (angularLog A.half t) := by
  intro e B
  have he : (e:ℂ) = A.half t := by
    exact Complex.ext (by simp [e]) (by simp [real_value ht])
  have hi : A.reflected (cay t) = cay e := by rw [he]; exact (cay_port hn).symm
  have hs : A.Site (cay (t:ℂ)*1) := by simpa using ht
  obtain ⟨hu,hv,hw⟩ := Atlas.rotateSites (cay_real t) (cay_real e) one_circ hs
  rw [mul_one,hi,mul_comm,circle_mul (cay_real e)] at hv
  rw [mul_one] at hw
  exact ⟨⟨hc.twist _ _,hu,hv⟩,hw.trans (angular hc ht hn).symm⟩

lemma turn_block {A : Atlas} {p q t e : ℝ}
    (h : label A q (-p)) (hp : 0 < 1+p*e) (hq : 0 < 1+q*e) :
    label (A.twist (cay_real t) (cay_real e)) (tilt e q) (-tilt e p) := by
  rw [show -tilt e p = tilt (-e) (-p) by unfold tilt; ring]
  exact label_twist (cay_real _) h hq (by linarith)

structure AwayStep (s : Height) (H : Hull r) (Y y t e : ℝ) : Prop where
  outerSite : s.slit.Site (point Y)
  innerSite : H.toAtlas.Site (point y)
  outerNe : s.slit.reflected (point Y) ≠ 1
  innerNe : H.reflected (point y) ≠ 1
  outerPos : 0 < 1+coordMove s.slit Y*t
  innerPos : 0 < 1+coordMove H.toAtlas y*e

lemma AwayStep.apply {t e : ℝ} (h : AwayStep s H Y y t e) (hc : A.Centered)
    (he : H.U = A.cutDomain s) (hy : Position A Y y b) :
    Position ((A.after H he).twist (cay_real t) (cay_real e)) (tilt t (coordMove s.slit Y))
      (tilt e (coordMove H.toAtlas y)) (passive H.toAtlas s.slit y Y b) :=
  (hy.slide hc he h.outerSite h.innerSite h.outerNe h.innerNe).rotateSites h.outerPos h.innerPos

def nextAtlas (A : Atlas) (he : H.U = A.cutDomain s) (t : ℝ) :=
  let B := A.after H he
  B.twist (cay_real t) (cay_real (B.half t).re)

lemma next_domain (he : H.U = A.cutDomain s) (t : ℝ) :
    (nextAtlas A he t).U = disk ∩ (fun z => s.slit.out (cay t*z)) ⁻¹' A.U := by
  ext z
  change (cay t*z ∈ disk ∧ s.slit.out (cay t*z) ∈ A.U) ↔ _
  rw [circ_disk (cay_real t)]
  rfl

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! One step at the first of the two active marks. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def nextPos (s : Height) (k X : ℝ) := tilt (k*s.d) (coordMove s.slit X)

variable {A : Atlas} {Y V : ℝ} {m : Marks} {r : ℝ}
  {s : Height} {H : Hull r}

lemma tilt_strict {x y e : ℝ} (hx : 0 < 1+x*e) (hy : 0 < 1+y*e) (hlt : x < y) :
    tilt e x < tilt e y := by
  rw [tilt,tilt,div_lt_div_iff₀ hx hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg e)]

def nextData (hs : 4*s.d < 1/2) (he : H.U = A.cutDomain s) (m : Marks)
    (p q k Y V : ℝ) :=
  move m Y V H (s.outer hs) (A.after H he).half p q s.d k

structure Prepared (A : Atlas) (m : Marks) (s : Height) {r : ℝ} (H : Hull r)
    (he : H.U = A.cutDomain s) (p q k Y V : ℝ) : Prop where
  site : (A.after H he).Site (cay (k*s.d:ℝ))
  norm : 1+(A.after H he).chart (k*s.d:ℝ) ≠ 0
  passY : AwayStep s H Y m.y (k*s.d) ((A.after H he).half (k*s.d:ℝ)).re
  passV : AwayStep s H V m.v (k*s.d) ((A.after H he).half (k*s.d:ℝ)).re
  near : 0 < 1+p*((A.after H he).half (k*s.d:ℝ)).re
  far : 0 < 1+q*((A.after H he).half (k*s.d:ℝ)).re
  left : coordMove H.toAtlas m.v < coordMove H.toAtlas m.y
  right : coordMove H.toAtlas m.y < p
  order : p ≤ q
  blocked : label (A.after H he) q (-p)

lemma Frame.turn {hs : 4*s.d < 1/2} {he : H.U = A.cutDomain s} {p q k : ℝ}
    (h : Frame A Y V m) (ht : Prepared A m s H he p q k Y V) :
    Frame (nextAtlas A he (k*s.d)) (nextPos s k Y) (nextPos s k V) (nextData hs he m p q k Y V) := by
  have hc := h.pin.center
  obtain ⟨hb,hj⟩ := Atlas.pin_turn (hc.after he) ht.site ht.norm
  refine ⟨hb,ht.passY.apply hc he h.second,ht.passV.apply hc he h.third,?_,hj,?_,?_,?_,?_⟩
  · exact ((hc.after he).twist_rad (cay_real (k*s.d)) (cay_real ((A.after H he).half (k*s.d:ℝ)).re)).trans
      ((hc.after_rad he).trans (by rw [h.innerRadius]; rfl))
  · exact tilt_strict ht.passV.innerPos ht.passY.innerPos ht.left
  · exact tilt_strict ht.passY.innerPos ht.near ht.right
  · exact tilt_mono ht.near ht.far ht.order
  exact turn_block ht.blocked ht.near ht.far

lemma Atlas.Centered.whole (hc : A.Centered) (he : A.U = disk) : A.innerRadius = 1 := by
  have hd := A.dIn
  rw [he] at hd
  have hm : MapsTo A.inn disk (closedBall (A.inn 0) 1) := by
    rw [hc.atZero]
    exact fun _ hz => ball_subset_closedBall (A.inTo (he.symm ▸ hz))
  exact le_antisymm (norm_deriv_le_one_of_mapsTo_ball hd hm one_pos) hc.rad_ge

lemma next_whole (he : H.U = A.cutDomain s) (t : ℝ) (ha : A.U = disk) :
    (nextAtlas A he t).U = disk := by
  rw [next_domain he,ha]
  exact inter_eq_left.mpr fun _ hz => s.slit.sub (s.slit.outTo ((circ_disk (cay_real t)).mpr hz))

lemma cap_after {W : Window} (h : W.CenteredMark A) (hs : W.Small s.d)
    (he : H.U = A.cutDomain s) :
    ball (1:ℂ) (2*(W.r/8)) ∩ disk ⊆ (A.after H he).U := by
  rintro z ⟨hz,hz'⟩
  have h1 := port_dist (lt_trans (mem_ball.mp hz) (by linarith [W.rlt]))
  refine ⟨hz',?_⟩
  change cay (s.push (port z)) ∈ A.U
  exact upper_cap W.rpos h.cap (s.push_off (port_maps hz')).1
    (by linarith [mem_ball.mp hz,s.push_norm (port z),hs.lt,W.rpos])

lemma site_after {W : Window} (h : W.CenteredMark A) (hs : W.Small s.d)
    (he : H.U = A.cutDomain s) {t : ℝ} (ht : |t| < W.r/8) :
    (A.after H he).Site (cay (t:ℂ)) := by
  have he' := cay_dist (v := (t:ℂ)) (by simp)
  rw [Complex.norm_real,Real.norm_eq_abs] at he'
  refine ⟨cay_real t,_,show 0 < 2*(W.r/8)-dist (cay t) 1 by linarith,?_⟩
  rintro z ⟨hz,hz'⟩
  exact cap_after h hs he ⟨mem_ball.mpr (by linarith [mem_ball.mp hz,dist_triangle z (cay t) 1]),hz'⟩

variable {ι : Type} {u : Ultrafilter ι} {d : ι → ℝ} {C a : ℝ} {G : ∀ i, Hull (C*d i)}

lemma Speed.point {X : ℝ} (h : Speed G u a) :
    ∀ᶠ i in (u : Filter ι), (G i).toAtlas.Site (ReunionAux.point X) ∧
      (G i).reflected (ReunionAux.point X) ≠ 1 := by
  have hp := (shift_point (A := G) h.small (Eventually.of_forall h.pos) h.limit
    (sq_pos_of_pos h.apos) (tendsto_const_nhds (x := X))).1
  filter_upwards [hp] with i hi
  obtain ⟨r,hr,hs⟩ := (G i).far_cap (by rw [← dist_eq_norm_sub]; exact hi.1 :
    C*d i < ‖ReunionAux.point X-1‖)
  exact ⟨⟨point_mem X,_,by positivity,hs⟩,hi.2⟩

lemma Speed.stays (h : Speed G u a) (X : ℝ) :
    Tendsto (fun i => coordMove (G i).toAtlas X) u (𝓝 X) := Expansion.limit (h.transport X)

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Two opposite motions of a fixed marked chart. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {s : ι → Height} {A : Atlas} {Y V : ℝ} {m : Marks}

structure Run (s : ι → Height) (u : Ultrafilter ι) : Prop where
  tiny : ∀ i, 4*(s i).d < 1/2
  shrink : Tendsto (fun i => (s i).d) u (𝓝 0)

namespace Run
variable (run : Run s u)
def scale := stepScale u (fun i => (s i).d) run.shrink (fun i => (s i).pos)

include run
lemma step (k : ℝ) : Expansion run.scale (fun i => k*(s i).d) 0 k 0 :=
  ((Expansion.step run.scale).const_mul k).coeff (mul_zero _) (mul_one _) (mul_zero _)

lemma away {C a k : ℝ} {H : ∀ i, Hull (C*(s i).d)}
    (vh : Speed (C := C) (h := fun i => (s i).d) H u a)
    {e : ι → ℝ} (he : Tendsto e u (𝓝 0)) (X x : ℝ) :
    ∀ᶠ i in (u : Filter ι), AwayStep (s i) (H i) X x (k*(s i).d) (e i) := by
  have vg := outer_speed run.tiny run.shrink
  have h1 := ((vg.stays X).mul (Expansion.limit (run.step k))).const_add 1
  have h2 := ((vh.stays x).mul he).const_add 1
  rw [mul_zero,add_zero] at h1 h2
  filter_upwards [vg.point (X := X),vh.point (X := x),h1.eventually (lt_mem_nhds zero_lt_one),
    h2.eventually (lt_mem_nhds zero_lt_one)] with i hg hh ht he'
  exact ⟨hg.1,hh.1,hg.2,hh.2,ht,he'⟩
end Run

def graft (s : Height) (k : ℝ) (z : ℂ) := s.slit.out (cay (k*s.d:ℝ)*z)

structure Grown (A : Atlas) (Y V : ℝ) (m : Marks) (s : Height) (k : ℝ)
    (T : Atlas) (n : Marks) : Prop where
  frame : Frame T (nextPos s k Y) (nextPos s k V) n
  smaller : n.R ≤ m.R
  domain : T.U = disk ∩ graft s k ⁻¹' A.U

lemma Frame.nonincrease (h : Frame A Y V m) (run : Run s u)
    {C : ℝ} {H : ∀ i, Hull (C*(s i).d)}
    (vh : Speed (C := C) (h := fun i => (s i).d) H u m.a)
    (hn : A.U ≠ disk) :
    ∀ᶠ i in (u : Filter ι), m.R*(H i).scale/((s i).outer (run.tiny i)).scale ≤ m.R := by
  have ha := h.pin.site.lt_one h.pin.center hn
  rw [h.jac] at ha
  have vg := outer_speed run.tiny run.shrink
  filter_upwards [vh.limit.eventually_lt vg.limit (by nlinarith [h.proper.a])]
    with i hi
  have hs := (div_lt_div_iff_of_pos_right (sq_pos_of_pos (s i).pos)).mp hi
  rw [Hull.tau,Hull.tau,sub_lt_sub_iff_right] at hs
  exact (div_le_iff₀ ((s i).outer (run.tiny i)).scale_pos).mpr
    (mul_le_mul_of_nonneg_left hs.le h.proper.R.le)

set_option maxHeartbeats 800000 in
lemma Frame.advance (h : Frame A Y V m) (run : Run s u) {W : Window} (hw : W.CenteredMark A)
    (hs : ∀ i, W.Small (s i).d) :
    ∃ (w : ℝ) (T : ℝ → ι → Atlas) (M : ℝ → ι → Marks), ∀ k : ℝ, k^2 = 2/3 →
      Motion run.scale m (M k) w k Y V ∧
        ∀ᶠ i in (u : Filter ι), Grown A Y V m (s i) k (T k i) (M k i) := by
  choose H he using fun i => hw.hull (s i) (hs i)
  let P (i : ι) := hw.pair (s i) (hs i) (he i)
  have f : ChartFamily P u A.chart := ⟨W.Tpos,W.mpos,fun _ => rfl,run.shrink⟩
  obtain ⟨w,h2⟩ := h.pin.second
  have h1 := h.pin.derivative
  rw [h.jac] at h1 h2
  have vh : Speed (C := W.C) (h := fun i => (s i).d) H u m.a := f.speed h.proper.a h1
  have vg := outer_speed run.tiny run.shrink
  obtain ⟨p,q,hp,hq,hpq⟩ := vh.enclose he h.block h.ends
  let T (k : ℝ) (i : ι) := nextAtlas A (he i) (k*(s i).d)
  let M (k : ℝ) (i : ι) := nextData (run.tiny i) (he i) m (p i) (q i) k Y V
  refine ⟨w,T,M,?_⟩
  intro k hk
  refine ⟨updated h.proper vh vg f.variation h.pin.hol h.pin.zero h1 h2 hp hq Y V hk,?_⟩
  have hd := run.step k
  have hj := (driver_motion f.variation h.pin.hol h.pin.zero h.proper.a h1 h2 hd hk).1
  have ht : Tendsto (fun i => k*(s i).d) u (𝓝 0) := hd.limit
  have hy := run.away (k := k) vh (Expansion.limit hj) Y m.y
  have hv := run.away (k := k) vh (Expansion.limit hj) V m.v
  have hb : ∀ᶠ i in (u : Filter ι), Prepared A m (s i) (H i) (he i) (p i) (q i) k Y V := by
    have hct := ht.ofReal
    rw [ofReal_zero] at hct
    filter_upwards [hpq,hy,hv,hp.ready hj,hq.ready hj,f.q_plus,
      (vh.stays m.v).eventually_lt (vh.stays m.y) h.ord,
      (vh.stays m.y).eventually_lt (Expansion.limit hp) h.before,
      hct.eventually (closedBall_mem_nhds (0:ℂ) W.Tpos),
      ht.eventually (ball_mem_nhds 0 (by linarith [W.rpos] : 0 < W.r/8))]
      with i hi hiy hiv hip hiq hf hl hr hz hstep
    rw [Real.dist_eq,sub_zero] at hstep
    exact ⟨site_after hw (hs i) (he i) hstep,hf _ hz,hiy,hiv,hip,hiq,hl,hr,hi.1,hi.2⟩
  have hr : ∀ᶠ i in (u : Filter ι), (M k i).R ≤ m.R := by
    by_cases hn : A.U = disk
    · filter_upwards [hb] with i hi
      have hfr : Frame (T k i) _ _ (M k i) := h.turn hi
      rw [← hfr.innerRadius,hfr.pin.center.whole (next_whole (he i) _ hn),← h.innerRadius]
      exact h.pin.center.rad_ge
    exact h.nonincrease run vh hn
  filter_upwards [hb,hr] with i hi hl
  exact ⟨h.turn hi,hl,next_domain (he i) _⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Reflection in the bisector of the two driving points. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def bisect (y : ℝ) (z : ℂ) := point y * conj z

lemma bisect_norm (y : ℝ) (z : ℂ) : ‖bisect y z‖ = ‖z‖ := by
  rw [bisect,norm_mul,norm_conj,on_circ.mp (point_mem y),one_mul]

lemma bisect_disk (y : ℝ) {z : ℂ} : bisect y z ∈ disk ↔ z ∈ disk := by
  rw [in_disk,bisect_norm,in_disk]

lemma bisect_circ (y : ℝ) {z : ℂ} (hz : z ∈ circ) : bisect y z ∈ circ := by
  rwa [on_circ,bisect_norm,← on_circ]

lemma bisect_twice (y : ℝ) (z : ℂ) : bisect y (bisect y z) = z := by
  rw [bisect,bisect,map_mul,conj_conj,circ_cancel (point_mem y)]

lemma bisect_zero (y : ℝ) : bisect y 0 = 0 := by rw [bisect,map_zero,mul_zero]
lemma bisect_one (y : ℝ) : bisect y 1 = point y := by rw [bisect,map_one,mul_one]
lemma bisect_self (y : ℝ) : bisect y (point y) = 1 := circle_mul (point_mem y)

lemma bisect_cont (y : ℝ) : Continuous (bisect y) := continuous_const.mul continuous_conj
lemma bisect_tendsto (y : ℝ) (z : ℂ) :
    Tendsto (bisect y) (𝓝[disk] z) (𝓝[disk] (bisect y z)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(bisect_cont y).continuousWithinAt.tendsto,
    Eventually.mono self_mem_nhdsWithin fun _ hw => (bisect_disk y).mpr hw⟩

def swapCoord (y x : ℝ) := (1+x*y)/(x-y)

lemma bisect_point {x y : ℝ} (hx : x ≠ y) :
    bisect y (point x) = point (swapCoord y x) := by
  rw [bisect]
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp ((on_circ.mp (point_mem x)).trans_ne one_ne_zero))
  rw [mul_assoc,mul_comm (conj _),circle_mul (point_mem x),mul_one]
  have hy := cay_ne (z := (y:ℂ)) (by simp)
  have hu := cay_ne (z := (x:ℂ)) (by simp)
  have hv := cay_ne (z := (swapCoord y x:ℂ)) (by simp)
  have hn : (x:ℂ)-y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx)
  unfold point cay
  rw [neg_mul_neg,neg_div',div_mul_div_comm,div_eq_div_iff hy (mul_ne_zero hv hu)]
  unfold swapCoord
  push_cast
  field_simp
  ring_nf
  simp only [show Complex.I ^ 3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul],Complex.I_sq]
  ring

lemma swap_diff {x y : ℝ} (hx : x ≠ y) : swapCoord y x - y = (1+y^2)/(x-y) := by
  have hn := sub_ne_zero.mpr hx
  unfold swapCoord
  field_simp
  ring

lemma swap_below {x y : ℝ} (hx : x < y) : swapCoord y x < y := by
  rw [← sub_neg,swap_diff hx.ne]
  exact div_neg_of_pos_of_neg (charge_positive y) (sub_neg.mpr hx)

lemma swap_above {x y : ℝ} (hx : y < x) : y < swapCoord y x := by
  rw [← sub_pos,swap_diff hx.ne']
  exact div_pos (charge_positive y) (sub_pos.mpr hx)

lemma swap_mono {x t y : ℝ} (hx : y < x) (ht : x ≤ t) : swapCoord y t ≤ swapCoord y x := by
  rw [← sub_le_sub_iff_right y,swap_diff hx.ne',swap_diff (hx.trans_le ht).ne']
  exact div_le_div_of_nonneg_left (charge_positive y).le (sub_pos.mpr hx) (by linarith)

def flipMap (Y y : ℝ) (f : ℂ → ℂ) := bisect y ∘ f ∘ bisect Y

lemma flipDiff {Y : ℝ} {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f (bisect Y z))
    (y : ℝ) : DifferentiableAt ℂ (flipMap Y y f) z ∧
      ‖deriv (flipMap Y y f) z‖ = ‖deriv f (bisect Y z)‖ := by
  have h := ((hf.hasDerivAt.comp_of_eq (conj z)
    ((hasDerivAt_id' (conj z)).const_mul (point Y)) rfl).conj_conj).const_mul (point y)
  rw [conj_conj] at h
  refine ⟨h.differentiableAt,?_⟩
  refine (congrArg norm h.deriv).trans ?_
  rw [norm_mul,norm_conj,norm_mul,on_circ.mp (point_mem y),one_mul,
    mul_one,on_circ.mp (point_mem Y),mul_one]

namespace Atlas

def flip (A : Atlas) (Y y : ℝ) : Atlas where
  U := bisect Y ⁻¹' A.U
  out := flipMap y Y A.out
  inn := flipMap Y y A.inn
  op := A.op.preimage (bisect_cont Y)
  sub := fun _ hz => (bisect_disk Y).mp (A.sub hz)
  dOut := fun _ hz => (flipDiff (A.out_diff ((bisect_disk y).mpr hz)) Y).1.differentiableWithinAt
  dIn := fun z hz => (flipDiff (A.in_diff (show bisect Y z ∈ A.U from hz)) y).1.differentiableWithinAt
  outTo := by
    intro z hz
    change bisect Y (bisect Y (A.out (bisect y z))) ∈ A.U
    rw [bisect_twice]
    exact A.outTo ((bisect_disk y).mpr hz)
  inTo := fun _ hz => (bisect_disk y).mpr (A.inTo hz)
  left := by
    intro z hz
    simp only [flipMap,Function.comp_apply,bisect_twice,A.left _ ((bisect_disk y).mpr hz)]
  right := by
    intro z hz
    simp only [flipMap,Function.comp_apply,bisect_twice,A.right _ (show bisect Y z ∈ A.U from hz)]

variable {A : Atlas} {Y y : ℝ} {z : ℂ}

lemma Centered.flip (h : A.Centered) (Y y : ℝ) : (A.flip Y y).Centered := by
  change bisect Y (A.out (bisect y 0)) = 0
  rw [bisect_zero,show A.out 0 = 0 from h,bisect_zero]

lemma Centered.flip_rad (h : A.Centered) (Y y : ℝ) : (A.flip Y y).innerRadius = A.innerRadius := by
  have hz : bisect Y 0 ∈ A.U := by rw [bisect_zero]; exact h.zero
  exact (flipDiff (A.in_diff hz) y).2.trans (by rw [bisect_zero]; rfl)

lemma flip_site (hz : z ∈ circ) (h : A.Site (bisect Y z)) (y : ℝ) :
    (A.flip Y y).Site z ∧ (A.flip Y y).reflected z = bisect y (A.reflected (bisect Y z)) ∧
      (A.flip Y y).J z = A.J (bisect Y z) := by
  have hs : (A.flip Y y).Site z := ⟨hz,Cap.of_eventually
    ((bisect_tendsto Y z).eventually h.cap.eventually)⟩
  have hf := flipDiff h.diff y
  have he : flipMap Y y A.reflected =ᶠ[𝓝[disk] z] (A.flip Y y).reflected := by
    filter_upwards [hs.cap.eventually] with w hw
    rw [(A.flip Y y).refl_in hw,flipMap,Function.comp_apply,Function.comp_apply,
      A.refl_in (show bisect Y w ∈ A.U from hw)]
    rfl
  have := circ_nb hz
  refine ⟨hs,tendsto_nhds_unique (hs.diff.continuousAt.continuousWithinAt.tendsto (s := disk))
    (hf.1.continuousAt.continuousWithinAt.tendsto.congr' he),?_⟩
  rw [J,← boundary_deriv hz hf.1 hs.diff he,hf.2]
  rfl

lemma flip_free (h : Free A.out (bisect y z)) (Y : ℝ) : Free (A.flip Y y).out z := by
  apply (h.comp (bisect_tendsto y z)).congr'
  exact Eventually.of_forall fun w => (bisect_norm Y (A.out (bisect y w))).symm

end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The reflection exchanges the drivers and leaves the weights unchanged. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma pair_comm (x y : ℝ) : pairLog x y = pairLog y x := by
  unfold pairLog
  rw [show x-y = -(y-x) by ring,Real.log_neg_eq_log]
  ring

lemma swap_log {x y : ℝ} (hx : x ≠ y) : leftLog (swapCoord y x) = pairLog y x := by
  have hn := sub_ne_zero.mpr hx
  have he : 1+swapCoord y x^2 = (1+y^2)*(1+x^2)/(x-y)^2 := by
    unfold swapCoord
    field_simp
    ring
  have hu := (charge_positive y).ne'
  have hv := (charge_positive x).ne'
  unfold pairLog leftLog
  rw [he,Real.log_div (mul_ne_zero hu hv) (pow_ne_zero 2 hn),Real.log_mul hu hv,Real.log_pow]
  push_cast
  ring

lemma swap_pair {x y : ℝ} (hx : x ≠ y) : pairLog y (swapCoord y x) = leftLog x := by
  rw [pairLog,swap_diff hx,Real.log_div (charge_positive y).ne' (sub_ne_zero.mpr hx),swap_log hx]
  unfold pairLog leftLog
  ring

def Marks.flip (m : Marks) : Marks :=
  ⟨m.R,m.b,m.a,m.g,m.y,swapCoord m.y m.v,swapCoord m.y m.q,swapCoord m.y m.p⟩

variable {A : Atlas} {Y V : ℝ} {m : Marks}
lemma Proper.flip_value (h : Proper m) (r : ℝ) : m.flip.value r = m.value r := by
  simp only [Marks.value,Marks.logValue,Marks.lz,Marks.flip,swap_log h.vy.ne,
    pair_comm (swapCoord m.y m.v),swap_pair h.vy.ne,pair_comm m.y m.v]
  congr 1
  ring

lemma Proper.flip_penalty (h : Proper m) (L : ℝ) : m.flip.penalty L = m.penalty L := by
  have hq := (h.yp.trans_le h.pq).ne'
  simp only [Marks.penalty,Marks.flip,swap_log h.vy.ne,pair_comm (swapCoord m.y m.v),
    swap_pair h.vy.ne,pair_comm m.y m.v,swap_log h.yp.ne',swap_log hq,
    swap_pair h.yp.ne',swap_pair hq]
  ring

lemma Frame.flip_block (h : Frame A Y V m) :
    label (A.flip Y m.y) (swapCoord m.y m.p) (-swapCoord m.y m.q) := by
  intro z hz hn
  have hn' : ¬Free A.out (bisect m.y z) := fun hf => hn (Atlas.flip_free hf Y)
  obtain ⟨x,hx,he⟩ := h.block _ (bisect_circ _ hz) hn'
  rw [neg_neg] at hx
  have hx' := h.before.trans_le hx.1
  refine ⟨swapCoord m.y x,?_,?_⟩
  · rw [neg_neg]
    exact ⟨swap_mono hx' hx.2,swap_mono h.before hx.1⟩
  rw [← bisect_point hx'.ne',← he,bisect_twice]

lemma Frame.flip (h : Frame A Y V m) (hv : V < Y) :
    Frame (A.flip Y m.y) Y (swapCoord Y V) m.flip := by
  have ht := Atlas.flip_site (Y := Y) (A := A) one_circ
    (by rw [bisect_one]; exact h.second.site) m.y
  have hy := Atlas.flip_site (Y := Y) (A := A) (point_mem Y)
    (by rw [bisect_self]; exact h.pin.site) m.y
  have hh := Atlas.flip_site (Y := Y) (A := A) (point_mem (swapCoord Y V))
    (by rw [← bisect_point hv.ne,bisect_twice]; exact h.third.site) m.y
  have he : bisect Y (point (swapCoord Y V)) = point V := by
    rw [← bisect_point hv.ne,bisect_twice]
  rw [bisect_one,h.second.image,bisect_self,h.second.jac] at ht
  rw [bisect_self,h.pin.tip,bisect_one,h.jac] at hy
  rw [he,h.third.image,bisect_point h.ord.ne,h.third.jac] at hh
  exact ⟨⟨h.pin.center.flip _ _,ht.1,ht.2.1⟩,⟨hy.1,hy.2.1,hy.2.2⟩,⟨hh.1,hh.2.1,hh.2.2⟩,
    (h.pin.center.flip_rad _ _).trans h.innerRadius,ht.2.2,swap_below h.ord,
    swap_above (h.before.trans_le h.ends),swap_mono h.before h.ends,h.flip_block⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! A finite collection of intersections of marked planar domains. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {α : Type} {U S : Set ℂ} {x : ℂ}

lemma capp_conn (x : ℂ) (r : ℝ) : IsPreconnected (ball x r ∩ disk) :=
  ((convex_ball x r).inter (convex_ball (0:ℂ) 1)).isPreconnected

lemma cap_closure (hx : x ∈ circ) (hc : Cap U x) : x ∈ closure U := by
  obtain ⟨r,hr,hs⟩ := hc
  exact closure_mono hs (isOpen_ball.inter_closure ⟨mem_ball_self hr,circ_closure hx⟩)

lemma touch_cap (hx : x ∈ circ) {r : ℝ} (hr : 0 < r)
    (hc : ball x r ∩ disk ⊆ U) (hs : S ⊆ disk) (ht : S ⊆ connectedComponentIn U 0)
    (hh : ∃ z ∈ S, z ∈ ball x r) : x ∈ closure (connectedComponentIn U 0) := by
  obtain ⟨z,hz,hz'⟩ := hh
  have h := (capp_conn x r).subset_connectedComponentIn ⟨hz',hs hz⟩ hc
  rw [← connectedComponentIn_eq (ht hz)] at h
  exact cap_closure hx ⟨r,hr,h⟩

def touches (Y V : ℝ) (S : Set ℂ) :=
  (1:ℂ) ∈ closure S ∧ point Y ∈ closure S ∧ point V ∈ closure S

def ambient (A : Finset α → Atlas) (J : Finset α) :=
  {z ∈ disk | ∀ i ∈ J, z ∈ (A {i}).U}

def joint (A : Finset α → Atlas) (J : Finset α) := connectedComponentIn (ambient A J) 0

def enabled (T : Finset (Finset α)) (J : Finset α) := ∀ i ∈ J, ({i} : Finset α) ∈ T

def Saturated (A : Finset α → Atlas) (T : Finset (Finset α)) (Y V : ℝ) :=
  ∀ J, enabled T J → touches Y V (joint A J) → J ∈ T ∧ joint A J ⊆ (A J).U

lemma ambient_open (A : Finset α → Atlas) (J : Finset α) : IsOpen (ambient A J) := by
  rw [show ambient A J = disk ∩ ⋂ i ∈ J, (A {i}).U by ext; simp [ambient]]
  exact open_disk.inter (isOpen_biInter_finset fun i _ => (A {i}).op)

lemma joint_open (A : Finset α → Atlas) (J : Finset α) : IsOpen (joint A J) :=
  (ambient_open A J).connectedComponentIn

lemma joint_inside (A : Finset α → Atlas) (J : Finset α) : joint A J ⊆ ambient A J :=
  connectedComponentIn_subset _ _

lemma joint_disk (A : Finset α → Atlas) (J : Finset α) : joint A J ⊆ disk :=
  fun _ hz => (joint_inside A J hz).1

lemma joint_zero {A : Finset α → Atlas} (h : ∀ J, (A J).Centered) (J : Finset α) :
    (0:ℂ) ∈ joint A J :=
  mem_connectedComponentIn ⟨zero_disk,fun _ _ => (h _).zero⟩

lemma joint_test {A : Finset α → Atlas} {J : Finset α} (hc : IsPreconnected S) (h0 : 0 ∈ S)
    (hd : S ⊆ disk) (hs : ∀ i ∈ J, S ⊆ (A {i}).U) : S ⊆ joint A J :=
  hc.subset_connectedComponentIn h0 fun _ hz => ⟨hd hz,fun i hi => hs i hi hz⟩

lemma touch_lift {A : Finset α → Atlas} {T : Finset (Finset α)} {Y V : ℝ}
    (h : Saturated A T Y V) {J : Finset α} (hen : enabled T J)
    (hs : S ⊆ joint A J) (ht : touches Y V S) : J ∈ T ∧ S ⊆ (A J).U := by
  have hm := closure_mono hs
  have hh := h J hen ⟨hm ht.1,hm ht.2.1,hm ht.2.2⟩
  exact ⟨hh.1,hs.trans hh.2⟩

structure Diagram (α : Type) (B : ℝ) where
  Y : ℝ
  V : ℝ
  order : V < Y
  A : Finset α → Atlas
  m : Finset α → Marks
  T : Finset (Finset α)
  frame : ∀ J, Frame (A J) Y V (m J)
  bound : ∀ J, (m J).R ≤ B
  empty : ∅ ∈ T
  whole : (A ∅).U = disk
  links : ∀ J ∈ T, enabled T J
  cover : ∀ J ∈ T, ∀ i ∈ J, (A J).U ⊆ (A {i}).U
  sat : Saturated A T Y V

namespace Diagram
variable {B : ℝ} (D : Diagram α B)
lemma center (J : Finset α) : (D.A J).Centered := (D.frame J).pin.center
lemma proper (J : Finset α) : Proper (D.m J) := (D.frame J).proper
lemma region (J : Finset α) (hJ : J ∈ D.T) : joint D.A J = (D.A J).U := by
  have hf := D.frame J
  have h := joint_test (D.A J).isConn.isPreconnected (D.center J).zero (D.A J).sub (D.cover J hJ)
  have hi := touch_lift D.sat (D.links J hJ) (Subset.rfl : joint D.A J ⊆ joint D.A J)
    ⟨closure_mono h (cap_closure one_circ hf.pin.site.cap),
      closure_mono h (cap_closure (point_mem D.Y) hf.second.site.cap),
      closure_mono h (cap_closure (point_mem D.V) hf.third.site.cap)⟩
  exact Subset.antisymm hi.2 h

lemma cap_any {x : ℂ} (h : ∀ J, Cap (D.A J).U x) (J : Finset α) :
    Cap (ambient D.A J) x := by
  apply Cap.of_eventually
  have he := (eventually_all_finset J).mpr fun i _ => (h {i}).eventually
  exact Eventually.mono (inter_mem self_mem_nhdsWithin he) fun _ hi => hi

lemma flip_sat :
    Saturated (fun J => (D.A J).flip D.Y (D.m J).y) D.T D.Y (swapCoord D.Y D.V) := by
  let F := fun J => (D.A J).flip D.Y (D.m J).y
  intro J hen ht
  let S := joint F J
  have hz := joint_zero (A := F) (fun J => (D.center J).flip _ _) J
  have hs : bisect D.Y '' S ⊆ joint D.A J := by
    have hc : IsPreconnected S := isPreconnected_connectedComponentIn
    apply joint_test (hc.image _ (bisect_cont D.Y).continuousOn) ⟨0,hz,bisect_zero D.Y⟩
    · rintro _ ⟨z,hz',rfl⟩
      exact (bisect_disk D.Y).mpr (joint_disk F J hz')
    intro i hi
    rintro _ ⟨z,hz',rfl⟩
    exact (joint_inside F J hz').2 i hi
  have hm : ∀ z ∈ closure S, bisect D.Y z ∈ closure (bisect D.Y '' S) :=
    fun _ hh => (bisect_cont D.Y).continuousWithinAt.mem_closure_image hh
  have hu := hm _ ht.1
  have hv := hm _ ht.2.1
  have hw := hm _ ht.2.2
  rw [bisect_one] at hu
  rw [bisect_self] at hv
  rw [← bisect_point D.order.ne,bisect_twice] at hw
  have he := touch_lift D.sat hen hs ⟨hv,hu,hw⟩
  exact ⟨he.1,image_subset_iff.mp he.2⟩

def flip : Diagram α B where
  Y := D.Y
  V := swapCoord D.Y D.V
  order := swap_below D.order
  A := fun J => (D.A J).flip D.Y (D.m J).y
  m := fun J => (D.m J).flip
  T := D.T
  frame := fun J => (D.frame J).flip D.order
  bound := D.bound
  empty := D.empty
  whole := by
    change bisect D.Y ⁻¹' (D.A ∅).U = disk
    rw [D.whole]
    exact Set.ext fun _ => bisect_disk D.Y
  links := D.links
  cover := fun J hJ i hi _ hz => D.cover J hJ i hi hz
  sat := D.flip_sat

end Diagram
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Tracking the access of the three marks to the common domain. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι α : Type} {u : Ultrafilter ι} {s : ι → Height} {B : ℝ}

lemma graft_maps (a : Height) (k : ℝ) : MapsTo (graft a k) disk disk :=
  fun _ hz => a.slit.sub (a.slit.outTo ((circ_disk (cay_real _)).mpr hz))

lemma graft_cont (a : Height) (k : ℝ) : ContinuousOn (graft a k) disk :=
  a.slit.dOut.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
    fun _ hz => (circ_disk (cay_real _)).mpr hz

lemma graft_zero (a : Height) (k : ℝ) : graft a k 0 = 0 := by
  rw [graft,mul_zero,a.pole_out]

lemma graft_tip {r : ℝ} {a : Height} {k : ℝ} (hd : a.d < r/8) (ht : |k*a.d| < min r 1/16)
    {z : ℂ} (hz : z ∈ disk) (hz' : dist z 1 < min r 1/16) :
    dist (graft a k z) 1 < r := by
  let v : ℂ := cay (k*a.d:ℝ)
  have hv : v ∈ circ := cay_real _
  have h1 : dist (v*z) v = dist z 1 := by
    rw [dist_eq_norm_sub,dist_eq_norm_sub,← mul_sub_one,norm_mul,on_circ.mp hv,one_mul]
  have h2 : dist v 1 ≤ 2*|k*a.d| := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (cay_dist (v := (↑(k*a.d):ℂ)) (by simp))
  have h3 : dist (v*z) 1 < min r 1/4 := by
    linarith [dist_triangle (v*z) v 1,abs_nonneg (k*a.d)]
  have ha := port_dist (lt_trans h3 (by linarith [min_le_right r 1]))
  have hn := a.push_norm (port (v*z))
  exact (cay_dist (a.push_off (port_maps ((circ_disk hv).mpr hz))).1.le).trans_lt
    (by change 2*‖a.push (port (v*z))‖ < r; linarith [min_le_left r 1,a.pos])

lemma cap_pull {U S : Set ℂ} {r : ℝ} (hr : 0 < r) (hu : ball 1 r ∩ disk ⊆ U)
    {a : Height} {k : ℝ} (hd : a.d < r/8) (ht : |k*a.d| < min r 1/16)
    (hs : S ⊆ disk) (hc : (1:ℂ) ∈ closure S)
    (hh : graft a k '' S ⊆ connectedComponentIn U 0) :
    (1:ℂ) ∈ closure (connectedComponentIn U 0) := by
  apply touch_cap one_circ hr hu ((graft_maps a k).image_subset.trans' (image_mono hs)) hh
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp hc (min r 1/16) (by positivity)
  exact ⟨_,mem_image_of_mem _ hz,graft_tip hd ht (hs hz) (by rwa [dist_comm])⟩

lemma reach_image {S : Set ℂ} {x y : ℂ} {f : ℂ → ℂ} (hs : S ⊆ disk)
    (hc : x ∈ closure S) (hf : Tendsto f (𝓝[disk] x) (𝓝 y)) : y ∈ closure (f '' S) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  apply mem_closure_of_tendsto (hf.mono_left (nhdsWithin_mono x hs))
  exact Eventually.mono self_mem_nhdsWithin fun _ hz => mem_image_of_mem _ hz

namespace Run
variable (run : Run s u)
include run

lemma passive (k X : ℝ) :
    ∀ᶠ i in (u : Filter ι), Tendsto (graft (s i) k)
      (𝓝[disk] (point (nextPos (s i) k X))) (𝓝 (point X)) := by
  have vg := outer_speed run.tiny run.shrink
  have h1 := ((vg.stays X).mul (Expansion.limit (run.step k))).const_add 1
  rw [mul_zero,add_zero] at h1
  filter_upwards [vg.point (X := X),h1.eventually (lt_mem_nhds zero_lt_one)] with i hi h
  have hc : (s i).slit.Centered := (s i).pole_out
  have hv := hi.1.out_tendsto hc
  have ht := circle_rotate (cay_real (k*(s i).d)) (z := point (nextPos (s i) k X))
  change (s i).slit.Site (point X) ∧ (s i).slit.reflected (point X) ≠ 1 at hi
  change 0 < 1 + coordMove (s i).slit X * (k * (s i).d) at h
  rw [nextPos,twist_cancel h,coordMove,point_coord hi.1.image hi.2] at ht
  exact hv.comp ht

lemma order {Y V : ℝ} (hv : V < Y) (k : ℝ) :
    ∀ᶠ i in (u : Filter ι), nextPos (s i) k V < nextPos (s i) k Y := by
  have vg := outer_speed run.tiny run.shrink
  have h1 (X : ℝ) := ((vg.stays X).mul (Expansion.limit (run.step k))).const_add 1
  simp only [mul_zero,add_zero] at h1
  filter_upwards [(h1 V).eventually (lt_mem_nhds zero_lt_one),
    (h1 Y).eventually (lt_mem_nhds zero_lt_one),(vg.stays V).eventually_lt (vg.stays Y) hv]
    with i hi hj hh using tilt_strict hi hj hh

lemma pull (D : Diagram α B) (J : Finset α) (k : ℝ) :
    ∀ᶠ i in (u : Filter ι), ∀ S : Set ℂ, S ⊆ disk →
      touches (nextPos (s i) k D.Y) (nextPos (s i) k D.V) S →
      graft (s i) k '' S ⊆ joint D.A J → touches D.Y D.V (joint D.A J) := by
  obtain ⟨r,hr,hu⟩ := D.cap_any (fun K => (D.frame K).pin.site.cap) J
  have ht : Tendsto (fun i => k*(s i).d) u (𝓝 0) := (run.step k).limit
  filter_upwards [run.passive k D.Y,run.passive k D.V,
    run.shrink.eventually (gt_mem_nhds (by positivity : (0:ℝ) < r/8)),
    ht.eventually (ball_mem_nhds 0 (by positivity : 0 < min r 1/16))] with i hy hv hd ht'
  rw [Real.dist_eq,sub_zero] at ht'
  intro S hs hc hh
  exact ⟨cap_pull hr hu hd ht' hs hc.1 hh,
    closure_mono hh (reach_image hs hc.2.1 hy),closure_mono hh (reach_image hs hc.2.2 hv)⟩

end Run

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Simultaneous variation of all the marked domains in a diagram. -/
open Set Filter Metric
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {α ι : Type} {B : ℝ} {s : ι → Height} {u : Ultrafilter ι}

lemma make_run [Finite α] (W : α → Window) :
    ∃ (s : ℝ → Height) (u : Ultrafilter ℝ), Run s u ∧ ∀ j i, (W j).Small (s i).d := by
  classical
  let P (x : ℝ) := 0 < x ∧ x < 1 ∧ 4*x < 1/2 ∧ ∀ j, (W j).Small x
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), P x := by
    have hf : ∀ᶠ x in 𝓝 (0:ℝ), ∀ j, (W j).Small x := eventually_all.mpr fun _ => Window.small _
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hf,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))]
      with x hx he hx'
    exact ⟨hx,by linarith,by linarith,he⟩
  obtain ⟨b,hb⟩ := hp.exists
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (𝓝[>] (0:ℝ))
  let d (x : ℝ) := if P x then x else b
  have hd (x : ℝ) : P (d x) := by unfold d; split <;> assumption
  have ht : Tendsto d u (𝓝 0) := by
    apply (tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)).congr'
    filter_upwards [hp.filter_mono hu] with x hx using (ite_eq_left hx).symm
  exact ⟨fun x => ⟨d x,(hd x).1,(hd x).2.1⟩,u,⟨fun x => (hd x).2.2.1,ht⟩,fun j i => (hd i).2.2.2 j⟩

namespace Diagram
variable (D : Diagram α B) {a : Height} {k : ℝ} {F : Finset α → Atlas} {M : Finset α → Marks}

def Moves (D : Diagram α B) (a : Height) (k : ℝ) (F : Finset α → Atlas)
    (M : Finset α → Marks) :=
  ∀ J, Grown (D.A J) D.Y D.V (D.m J) a k (F J) (M J)

def Pulls (D : Diagram α B) (a : Height) (k : ℝ) :=
  ∀ J S, S ⊆ disk → touches (nextPos a k D.Y) (nextPos a k D.V) S →
    graft a k '' S ⊆ joint D.A J → touches D.Y D.V (joint D.A J)

lemma grow_sat (h : D.Moves a k F M) (hp : D.Pulls a k) :
    Saturated F D.T (nextPos a k D.Y) (nextPos a k D.V) := by
  intro J hen ht
  have hd := joint_disk F J
  have hz := joint_zero (A := F) (fun K => (h K).frame.pin.center) J
  have hs : graft a k '' joint F J ⊆ joint D.A J := by
    have hc : IsPreconnected (joint F J) := isPreconnected_connectedComponentIn
    apply joint_test (hc.image _ ((graft_cont a k).mono hd)) ⟨0,hz,graft_zero a k⟩
      ((image_mono hd).trans (graft_maps a k).image_subset)
    intro i hi
    rintro _ ⟨z,hz',rfl⟩
    have hu := (joint_inside F J hz').2 i hi
    rw [(h {i}).domain] at hu
    exact hu.2
  obtain ⟨hj,hu⟩ := D.sat J hen (hp J _ hd ht hs)
  refine ⟨hj,?_⟩
  rw [(h J).domain]
  exact subset_inter hd (image_subset_iff.mp (hs.trans hu))

lemma realize (h : D.Moves a k F M) (hp : D.Pulls a k)
    (ho : nextPos a k D.V < nextPos a k D.Y) :
    ∃ D' : Diagram α B, D'.T = D.T ∧ D'.m = M := by
  have he : (F ∅).U = disk := by
    rw [(h ∅).domain,D.whole]
    exact inter_eq_left.mpr (graft_maps a k)
  have hc : ∀ J ∈ D.T, ∀ i ∈ J, (F J).U ⊆ (F {i}).U := by
    intro J hj i hi
    rw [(h J).domain,(h {i}).domain]
    exact inter_subset_inter_right _ (preimage_mono (D.cover J hj i hi))
  exact ⟨⟨_,_,ho,F,M,D.T,fun J => (h J).frame,fun J => (h J).smaller.trans (D.bound J),
    D.empty,he,D.links,hc,D.grow_sat h hp⟩,rfl,rfl⟩

lemma progress [Fintype α] (run : Run s u)
    {F : Finset α → ι → Atlas} {M : Finset α → ι → Marks}
    (h : ∀ J, ∀ᶠ i in (u : Filter ι),
      Grown (D.A J) D.Y D.V (D.m J) (s i) k (F J i) (M J i)) :
    ∀ᶠ i in (u : Filter ι), ∃ D' : Diagram α B, D'.T = D.T ∧ D'.m = fun J => M J i := by
  classical
  have hp : ∀ᶠ i in (u : Filter ι), D.Pulls (s i) k := eventually_all.mpr fun J => run.pull D J k
  filter_upwards [hp,run.order D.order k,eventually_all.mpr h] with i hi ho hg
  exact D.realize (F := fun J => F J i) (M := fun J => M J i) hg hi ho

lemma fluctuate [Fintype α] :
    ∃ (l : Scale ℝ ℝ) (P Q : Finset α → ℝ → Marks), l.l.NeBot ∧
      (∀ J, BothSteps l (D.m J) (P J) (Q J) D.Y D.V) ∧
      (∀ᶠ i in l.l, ∃ D' : Diagram α B, D'.T = D.T ∧ D'.m = fun J => P J i) ∧
      (∀ᶠ i in l.l, ∃ D' : Diagram α B, D'.T = D.T ∧ D'.m = fun J => Q J i) := by
  classical
  choose W hw using fun J => (D.frame J).pin.mark
  obtain ⟨s,u,run,hs⟩ := make_run W
  choose w F M h using fun J => (D.frame J).advance run (hw J) (hs J)
  let k := Real.sqrt (2/3)
  have hk : k^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have hk' : (-k)^2 = 2/3 := by rw [neg_sq,hk]
  exact ⟨run.scale,fun J => M J k,fun J => M J (-k),show (u : Filter ℝ).NeBot by infer_instance,
    fun J => ⟨w J,k,(h J k hk).1,(h J (-k) hk').1⟩,
    D.progress run (F := fun J => F J k) (fun J => (h J k hk).2),
    D.progress run (F := fun J => F J (-k)) (fun J => (h J (-k) hk').2)⟩

end Diagram
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The barrier controls all four point coordinates in both orientations. -/
open Set Filter
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {m : Marks} {L r : ℝ} {Y V : ℝ} {A : Atlas}

lemma left_nonpos (t : ℝ) : leftLog t ≤ 0 := by
  have h := Real.log_nonneg (show 1 ≤ 1+t^2 by nlinarith)
  unfold leftLog
  linarith

lemma pair_nonpos {x y : ℝ} (h : x < y) : pairLog x y ≤ 0 := by
  rw [← swap_log h.ne']
  exact left_nonpos _

lemma Marks.value_pos (m : Marks) (r : ℝ) : 0 < m.value r := Real.exp_pos _
lemma Marks.size_nonneg (m : Marks) : 0 ≤ m.size := by unfold size; positivity

namespace Frame
variable (h : Frame A Y V m)
include h

lemma one : 1 ≤ m.R := h.innerRadius ▸ h.pin.center.rad_ge

lemma a_le : m.a ≤ 1 := h.jac ▸ h.pin.site.le_one h.pin.center

lemma a_sq : m.a^2 ≤ 1 := by nlinarith [h.a_le,h.proper.a]

lemma b_le : m.b ≤ 1 := h.second.jac ▸ h.second.site.le_one h.pin.center

lemma g_le : m.g ≤ 1 := h.third.jac ▸ h.third.site.le_one h.pin.center

lemma penalty_bounds (hl : 0 ≤ L) :
    0 ≤ m.penalty L ∧ -leftLog m.y ≤ m.penalty L ∧ -leftLog m.v ≤ m.penalty L ∧
      -leftLog m.p ≤ m.penalty L ∧ -leftLog m.q ≤ m.penalty L := by
  have hR := mul_nonneg hl (Real.log_nonneg h.one)
  have hy := left_nonpos m.y
  have hv := left_nonpos m.v
  have hp := left_nonpos m.p
  have hq := left_nonpos m.q
  have hvy := pair_nonpos h.ord
  have hyp := pair_nonpos h.before
  have hyq := pair_nonpos (h.before.trans_le h.ends)
  unfold Marks.penalty
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma penalty_nonneg (hl : 0 ≤ L) : 0 ≤ m.penalty L := (h.penalty_bounds hl).1

lemma size_bound (hl : 0 ≤ L) {C : ℝ} (hc : m.penalty L ≤ C) :
    m.size ≤ 4*Real.exp (2*C) := by
  have ht (x : ℝ) (hx : -leftLog x ≤ m.penalty L) : x^2 ≤ Real.exp (2*C) := by
    have hh : Real.log (1+x^2) ≤ 2*C := by unfold leftLog at hx; linarith
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_log (charge_positive _)] at he
    linarith
  obtain ⟨_,hy,hv,hp,hq⟩ := h.penalty_bounds hl
  unfold Marks.size
  linarith [ht _ hy,ht _ hv,ht _ hp,ht _ hq]

lemma value_upper (hr : 0 ≤ r) {B : ℝ} (hb : m.R ≤ B) :
    m.value r ≤ Real.exp (exponent r * Real.log B) := by
  have hr' : 0 ≤ exponent r := by unfold exponent; positivity
  have ha := Real.log_nonpos h.proper.a.le h.a_le
  have hb' := Real.log_nonpos h.proper.b.le h.b_le
  have hg := Real.log_nonpos h.proper.g.le h.g_le
  have hm : 0 ≤ middle r := by unfold middle; positivity
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_log h.proper.R hb) hr'
  have ht := mul_nonpos_of_nonneg_of_nonpos hm hg
  have hv := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*r/8 by positivity)
    (add_nonpos (left_nonpos m.v) (pair_nonpos h.ord))
  apply Real.exp_le_exp.mpr
  unfold Marks.logValue Marks.lz
  linarith [left_nonpos m.y]

end Frame

def parity {α : Type} (J : Finset α) := (-1:ℝ)^J.card

lemma parity_abs {α : Type} (J : Finset α) : |parity J| = 1 := by simp [parity]

lemma parity_lower {α : Type} (J : Finset α) : -1 ≤ parity J :=
  by linarith [neg_le_abs (parity J),parity_abs J]

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The normalized inclusion-exclusion sum on a diagram. -/
open Set Filter
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
namespace Diagram
variable {α : Type} {B L r ε : ℝ} (D : Diagram α B)

def total (r : ℝ) := ∑ J ∈ D.T, (D.m J).value r
def share (r : ℝ) (J : Finset α) :=
  if J ∈ D.T then (D.m J).value r / D.total r else 0
def score (r L ε : ℝ) :=
  (∑ J ∈ D.T, Motion.objective (D.m J) r (parity J) L ε) / D.total r

def Minimal (r L ε : ℝ) := ∀ D' : Diagram α B, D.score r L ε ≤ D'.score r L ε

lemma total_pos (r : ℝ) : 0 < D.total r :=
  Finset.sum_pos (fun J _ => (D.m J).value_pos r) ⟨_,D.empty⟩

lemma share_nonneg (r : ℝ) (J : Finset α) : 0 ≤ D.share r J := by
  unfold share
  split
  · exact (div_pos ((D.m _).value_pos _) (D.total_pos _)).le
  exact le_rfl

lemma share_pos (r : ℝ) {J : Finset α} : 0 < D.share r J ↔ J ∈ D.T := by
  unfold share
  split
  · exact iff_of_true (div_pos ((D.m _).value_pos _) (D.total_pos _)) (by assumption)
  exact iff_of_false (lt_irrefl _) (by assumption)

lemma share_le (r : ℝ) (J : Finset α) : D.share r J ≤ 1 := by
  unfold share
  split
  next h =>
    exact (div_le_one (D.total_pos r)).mpr
      (Finset.single_le_sum (f := fun K => (D.m K).value r) (fun _ _ =>
        ((D.m _).value_pos _).le) h)
  exact zero_le_one

lemma flip_total (r : ℝ) : D.flip.total r = D.total r := by
  unfold total
  exact Finset.sum_congr rfl fun J _ => (D.proper J).flip_value r

lemma flip_share (r : ℝ) (J : Finset α) : D.flip.share r J = D.share r J := by
  unfold share
  rw [D.flip_total]
  change (if J ∈ D.T then (D.m J).flip.value r / D.total r else 0) = _
  rw [(D.proper J).flip_value]

lemma flip_score (r L ε : ℝ) : D.flip.score r L ε = D.score r L ε := by
  unfold score
  rw [D.flip_total]
  refine congrArg (fun x : ℝ => x / D.total r) ?_
  apply Finset.sum_congr rfl
  intro J _
  change Motion.objective (D.m J).flip r (parity J) L ε = Motion.objective (D.m J) r (parity J) L ε
  rw [Motion.objective,(D.proper J).flip_value,(D.proper J).flip_penalty]
  rfl

lemma Minimal.flip {D : Diagram α B} (h : D.Minimal r L ε) : D.flip.Minimal r L ε :=
  fun E => (D.flip_score r L ε).trans_le (h E)

def net (r L ε d : ℝ) :=
  ∑ J ∈ D.T, Motion.objective (D.m J) r (parity J-d) L ε

lemma net_eq (r L ε d : ℝ) : D.net r L ε d = (D.score r L ε-d)* D.total r := by
  rw [score,sub_mul,div_mul_cancel₀ _ (D.total_pos r).ne',total,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold Motion.objective; ring

lemma net_zero (r L ε : ℝ) : D.net r L ε (D.score r L ε) = 0 := by
  rw [net_eq,sub_self,zero_mul]

lemma Minimal.net_pos {D : Diagram α B} (h : D.Minimal r L ε) (E : Diagram α B) :
    0 ≤ E.net r L ε (D.score r L ε) := by
  rw [net_eq]
  exact mul_nonneg (sub_nonneg.mpr (h E)) (E.total_pos r).le

variable [Fintype α]

lemma average (r : ℝ) (f : Finset α → ℝ) :
    ∑ J, D.share r J * f J = (∑ J ∈ D.T, (D.m J).value r * f J) / D.total r := by
  classical
  rw [Finset.sum_div]
  rw [← Finset.sum_subset (Finset.subset_univ D.T) (f := fun J => D.share r J * f J)
    (fun J _ hJ => by rw [share,ite_eq_right hJ,zero_mul])]
  exact Finset.sum_congr rfl fun J hJ => by rw [share,ite_eq_left hJ,div_mul_eq_mul_div]

lemma share_sum (r : ℝ) : ∑ J, D.share r J = 1 := by
  simpa only [mul_one,div_self (D.total_pos r).ne'] using
    (D.average r (fun _ => 1)).trans (show (∑ J ∈ D.T, (D.m J).value r * 1) / D.total r = 1 by
      simp only [mul_one]; exact div_self (D.total_pos r).ne')

lemma score_eq (r L ε : ℝ) : D.score r L ε =
    ∑ J, D.share r J * (parity J+ε*(D.m J).penalty L) := (D.average r _).symm

lemma score_pad (r L ε : ℝ) : D.score r L ε + 1 =
    ∑ J, D.share r J * (parity J+1+ε*(D.m J).penalty L) := by
  calc
    _ = (∑ J, D.share r J * (parity J+ε*(D.m J).penalty L)) + ∑ J, D.share r J :=
      congrArg₂ (· + ·) (D.score_eq r L ε) (D.share_sum r).symm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring

lemma lower (r : ℝ) (hl : 0 ≤ L) (he : 0 ≤ ε) : -1 ≤ D.score r L ε := by
  have h : 0 ≤ D.score r L ε + 1 := by
    rw [score_pad]
    exact Finset.sum_nonneg fun J _ => mul_nonneg (D.share_nonneg r J)
      (add_nonneg (by linarith [parity_lower J]) (mul_nonneg he ((D.frame J).penalty_nonneg hl)))
  linarith

lemma pad_bound (r : ℝ) (hl : 0 ≤ L) (he : 0 ≤ ε) (J : Finset α) :
    D.share r J * (ε*(D.m J).penalty L) ≤ D.score r L ε + 1 := by
  rw [score_pad]
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (show 0 ≤ parity J + 1 by linarith [parity_lower J])) (D.share_nonneg r J)) ?_
  exact Finset.single_le_sum (f := fun K => D.share r K * (parity K + 1 + ε*(D.m K).penalty L))
    (fun K _ => mul_nonneg (D.share_nonneg r K) (add_nonneg (by linarith [parity_lower K])
      (mul_nonneg he ((D.frame K).penalty_nonneg hl)))) (Finset.mem_univ J)

end Diagram
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The second variation at any minimum of the normalized sum. -/
open Set Filter
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def debit (L : ℝ) (m : Marks) := L*(1-m.a^2)+m.a^2*m.size/24

lemma Frame.debit_nonneg {A : Atlas} {Y V L : ℝ} {m : Marks} (h : Frame A Y V m)
    (hl : 0 ≤ L) : 0 ≤ debit L m := by
  exact add_nonneg (mul_nonneg hl (sub_nonneg.mpr h.a_sq))
    (div_nonneg (mul_nonneg (sq_nonneg _) m.size_nonneg) (by norm_num))

namespace Diagram.Minimal
variable {α : Type} [Fintype α] {B L r ε : ℝ} {D : Diagram α B} (h : D.Minimal r L ε)
include h
open Motion

lemma first (he : 0 < ε) : 0 ≤ ∑ J ∈ D.T, (D.m J).value r * growthGain L r (D.m J) := by
  obtain ⟨s,P,Q,hs,hm,hp,hq⟩ := D.fluctuate
  let d := D.score r L ε
  let c (J : Finset α) := parity J-d
  let f (M : Finset α → ℝ → Marks) (J : Finset α) (i : ℝ) := objective (M J i) r (c J) L ε
  have hh := Expansion.sum (F := fun J i => (f P J i + f Q J i)/2) D.T
    (A := fun J => objective (D.m J) r (c J) L ε) (B := fun _ => 0)
    (C := fun J => commonDrift r D.Y D.V * objective (D.m J) r (c J) L ε +
      ε*(D.m J).value r*growthGain L r (D.m J)) (fun J _ => (hm J).mean r (c J) L ε)
  have hz : (∑ J ∈ D.T, objective (D.m J) r (c J) L ε) = 0 := D.net_zero _ _ _
  have ha : ∀ᶠ i in s.l, 0 ≤ ∑ J ∈ D.T, (f P J i + f Q J i)/2 := by
    filter_upwards [hp,hq] with i hi hj
    obtain ⟨U,hu,hp'⟩ := hi
    obtain ⟨V,hv,hq'⟩ := hj
    have h1 := h.net_pos U
    have h2 := h.net_pos V
    rw [net,hu,hp'] at h1
    rw [net,hv,hq'] at h2
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    exact div_nonneg (add_nonneg h1 h2) (by norm_num)
  simp only [hz,Finset.sum_const_zero] at hh
  have ht := hh.lower ha
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hz,mul_zero,zero_add] at ht
  simp_rw [mul_assoc ε] at ht
  rw [← Finset.mul_sum] at ht
  exact nonneg_of_mul_nonneg_right ht he

lemma total (he : 0 < ε) (hr : 0 ≤ r) (hr' : r ≤ 4) :
    ∑ J, D.share r J * debit L (D.m J) ≤ 16 := by
  have hf := h.first he
  have hb := Finset.sum_le_sum (s := D.T) fun J _ =>
    mul_le_mul_of_nonneg_left (gain_upper hr hr' L (D.m J) (D.frame J).a_sq)
      ((D.m J).value_pos r).le
  have hh : (0:ℝ) ≤ ∑ J, D.share r J * (16 - debit L (D.m J)) := by
    rw [D.average]
    exact div_nonneg (hf.trans hb) (D.total_pos r).le
  simp_rw [mul_sub] at hh
  rwa [Finset.sum_sub_distrib,← Finset.sum_mul,D.share_sum,one_mul,sub_nonneg] at hh

lemma debit_bound (he : 0 < ε) (hl : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 4)
    (J : Finset α) : D.share r J * debit L (D.m J) ≤ 16 := by
  refine le_trans ?_ (h.total he hr hr')
  exact Finset.single_le_sum (f := fun K => D.share r K * debit L (D.m K))
    (fun K _ => mul_nonneg (D.share_nonneg r K) ((D.frame K).debit_nonneg hl))
    (Finset.mem_univ J)

lemma reverse_bound (he : 0 < ε) (hl : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 4)
    (J : Finset α) : D.share r J * debit L (D.m J).flip ≤ 16 := by
  have hh := h.flip.debit_bound he hl hr hr' J
  rw [D.flip_share] at hh
  exact hh

end Diagram.Minimal
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Limits of locally bounded holomorphic maps and of their derivatives. -/
open Set Metric Filter Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {F : ι → ℂ → ℂ} {x : ℂ}

def here (u : Ultrafilter ι) (F : ι → ℂ → ℂ) (x : ℂ) :=
  (u : Filter ι).limUnder (fun i => F i x)

def NormalAt (u : Ultrafilter ι) (F : ι → ℂ → ℂ) (x : ℂ) :=
  ∃ r M : ℝ, 0 < r ∧ ∀ᶠ i in (u : Filter ι), BoundedHol (F i) x r M

lemma normal_moving {v : ι → ℂ} {r M : ℝ} (hr : 0 < r)
    (hv : Tendsto v u (𝓝 x)) (hb : ∀ᶠ i in (u : Filter ι), BoundedHol (F i) (v i) r M) :
    NormalAt u F x := by
  refine ⟨r/2,M,half_pos hr,?_⟩
  filter_upwards [hv.eventually (ball_mem_nhds x (half_pos hr)),hb] with i hi hh
  exact hh.subball (by rw [dist_comm]; exact hi.le)

namespace NormalAt
variable (h : NormalAt u F x)
include h

lemma near : ∀ᶠ z in 𝓝 x, NormalAt u F z := by
  obtain ⟨r,M,hr,hb⟩ := h
  filter_upwards [ball_mem_nhds x (half_pos hr)] with z hz
  exact ⟨r/2,M,half_pos hr,hb.mono fun _ hi => hi.subball hz.le⟩

lemma limit : Tendsto (fun i => F i x) u (𝓝 (here u F x)) := by
  obtain ⟨r,M,hr,hb⟩ := h
  exact (limUnder_eq_iff (bounded_limit (hb.mono fun _ hi => hi.value hr))).mp rfl

lemma moving {v : ι → ℂ} (hv : Tendsto v u (𝓝 x)) :
    Tendsto (fun i => F i (v i)) u (𝓝 (here u F x)) := by
  obtain ⟨r,M,hr,hb⟩ := h
  exact bounded_arg hr hb (limit ⟨r,M,hr,hb⟩) hv

lemma derivative : NormalAt u (fun i => deriv (F i)) x := by
  obtain ⟨r,M,hr,hb⟩ := h
  exact ⟨r/2,2*M/(r/2),half_pos hr,hb.mono fun _ hi => hi.derivative hr⟩

lemma hasDeriv : HasDerivAt (here u F) (here u (fun i => deriv (F i)) x) x := by
  have ht := h.limit
  have hd := h.derivative.limit
  have hn := h.near
  obtain ⟨r,M,hr,hb⟩ := h
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  let K := 2*(2*M/r)/r
  have hz : Tendsto (fun z : ℂ => K*‖z-x‖) (𝓝[≠] x) (𝓝 0) := by
    simpa using ((((tendsto_id (α := ℂ)).mono_left
      (nhdsWithin_le_nhds (s := {x}ᶜ) (a := x))).sub_const x).norm.const_mul K)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hn,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with z hz' hi hv
  have hzx : z ≠ x := hz'
  rw [slope_def_field]
  apply le_of_tendsto ((((hi.limit.sub ht).div_const (z-x)).sub hd).norm)
  filter_upwards [hb] with i hbi
  have hh := (hbi.slope hr).change hr hv
  rw [dslope_same,dslope_of_ne _ hzx,slope_def_field] at hh
  exact hh

lemma diff : DifferentiableAt ℂ (here u F) x := h.hasDeriv.differentiableAt

lemma deriv_moving {v : ι → ℂ} (hv : Tendsto v u (𝓝 x)) :
    Tendsto (fun i => deriv (F i) (v i)) u (𝓝 (deriv (here u F) x)) := by
  rw [h.hasDeriv.deriv]
  exact h.derivative.moving hv

lemma deriv_limit : Tendsto (fun i => deriv (F i) x) u (𝓝 (deriv (here u F) x)) :=
  h.deriv_moving tendsto_const_nhds

lemma unique {g : ℂ → ℂ} (hx : x ∈ circ) (hg : DifferentiableAt ℂ g x)
    (he : ∀ᶠ z in 𝓝[disk] x, Tendsto (fun i => F i z) u (𝓝 (g z))) :
    here u F x = g x ∧ deriv (here u F) x = deriv g x := by
  have h' : (here u F) =ᶠ[𝓝[disk] x] g := he.mono fun _ hz => hz.limUnder_eq
  have := circ_nb hx
  exact ⟨tendsto_nhds_unique ((h.diff.continuousAt.continuousWithinAt.tendsto
    (s := disk)).congr' h') hg.continuousAt.continuousWithinAt.tendsto,
    boundary_deriv hx h.diff hg h'⟩

end NormalAt
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Behavior of the eventual interior under intersections and passage to components. -/
open Set Filter Metric
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι α : Type} {u : Ultrafilter ι} {U V : ι → Set ℂ} {S : Set ℂ} {x : ℂ}

def stable (u : Ultrafilter ι) (U : ι → Set ℂ) :=
  {z | ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in (u : Filter ι), ball z r ⊆ U i}

lemma stable_of_open (ho : IsOpen S) (h : ∀ᶠ i in (u : Filter ι), S ⊆ U i) :
    S ⊆ stable u U := by
  intro z hz
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp ho z hz
  exact ⟨r,hr,h.mono fun _ hs => hh.trans hs⟩

lemma stable_open (u : Ultrafilter ι) (U : ι → Set ℂ) : IsOpen (stable u U) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨r,hr,h⟩
  exact ⟨_,stable_of_open isOpen_ball h,isOpen_ball,mem_ball_self hr⟩

lemma stable_mem (h : x ∈ stable u U) : ∀ᶠ i in (u : Filter ι), x ∈ U i := by
  obtain ⟨r,hr,hh⟩ := h
  exact hh.mono fun _ hi => hi (mem_ball_self hr)

lemma stable_mono (h : ∀ᶠ i in (u : Filter ι), U i ⊆ V i) : stable u U ⊆ stable u V := by
  rintro z ⟨r,hr,hh⟩
  exact ⟨r,hr,(hh.and h).mono fun _ hi => hi.1.trans hi.2⟩

lemma stable_inter (hu : x ∈ stable u U) (hv : x ∈ stable u V) :
    x ∈ stable u (fun i => U i ∩ V i) := by
  obtain ⟨r,hr,hh⟩ := hu
  obtain ⟨s,hs,hk⟩ := hv
  exact ⟨min r s,lt_min hr hs,(hh.and hk).mono fun _ hi =>
    subset_inter ((ball_subset_ball (min_le_left _ _)).trans hi.1)
      ((ball_subset_ball (min_le_right _ _)).trans hi.2)⟩

lemma stable_ambient {A : ι → Finset α → Atlas} {J : Finset α} (hd : x ∈ disk)
    (h : ∀ j ∈ J, x ∈ stable u (fun i => (A i {j}).U)) :
    x ∈ stable u (fun i => ambient (A i) J) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simpa only [ambient,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,forall_const,
      and_true,ofPred_mem_eq] using
        (stable_of_open (u := u) (U := fun _ => disk) open_disk
          (Eventually.of_forall fun _ => Subset.rfl) hd)
  | @insert j K hj ih =>
    have hp := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    have hq := h j (Finset.mem_insert_self _ _)
    refine stable_mono (U := fun i => ambient (A i) K ∩ (A i {j}).U) ?_ (stable_inter hp hq)
    apply Eventually.of_forall
    rintro i z ⟨hz,hz'⟩
    refine ⟨hz.1,?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|hh
    · exact hz'
    exact hz.2 l hh

def cell (U : ι → Set ℂ) (i : ι) := connectedComponentIn (U i) 0

lemma stable_cell_or (hx : x ∈ stable u U) :
    x ∈ stable u (cell U) ∨ x ∈ stable u (fun i => (cell U i)ᶜ) := by
  obtain ⟨r,hr,hh⟩ := hx
  by_cases he : ∀ᶠ i in (u : Filter ι), x ∈ cell U i
  · left
    refine ⟨r,hr,?_⟩
    filter_upwards [hh,he] with i hi hi'
    have h := isPreconnected_ball.subset_connectedComponentIn (mem_ball_self hr) hi
    rwa [← connectedComponentIn_eq hi'] at h
  right
  refine ⟨r,hr,?_⟩
  filter_upwards [hh,Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)] with i hi hi'
  intro z hz hz'
  have h := isPreconnected_ball.subset_connectedComponentIn hz hi
  rw [← connectedComponentIn_eq (show z ∈ connectedComponentIn (U i) 0 from hz')] at h
  exact hi' (h (mem_ball_self hr))

lemma stable_cell (hc : IsPreconnected S) (h0 : 0 ∈ S) (hs : S ⊆ stable u U) :
    S ⊆ stable u (cell U) := by
  let T := stable u (fun i => (cell U i)ᶜ)
  have he (z : ℂ) (hz : z ∈ stable u (cell U)) (hz' : z ∈ T) : False := by
    obtain ⟨_,hi,hj⟩ := ((stable_mem hz).and (stable_mem hz')).exists
    exact hj hi
  have h0' : (0:ℂ) ∈ stable u (cell U) := by
    refine (stable_cell_or (hs h0)).resolve_right ?_
    intro hh
    obtain ⟨_,hi,hj⟩ := ((stable_mem (hs h0)).and (stable_mem hh)).exists
    exact hj (mem_connectedComponentIn hi)
  intro z hz
  refine (stable_cell_or (hs hz)).resolve_right ?_
  intro ht
  obtain ⟨w,_,hw,hw'⟩ := hc _ T (stable_open _ _) (stable_open _ _)
    (fun _ hv => stable_cell_or (hs hv)) ⟨_,h0,h0'⟩ ⟨_,hz,ht⟩
  exact he w hw hw'

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Kernel convergence of bounded centered conformal maps. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {A : ι → Atlas} {G : Atlas} {z : ℂ}

def region (u : Ultrafilter ι) (A : ι → Atlas) :=
  connectedComponentIn (stable u (fun i => (A i).U)) 0

lemma outer_normal (u : Ultrafilter ι) (A : ι → Atlas) (hz : z ∈ disk) :
    NormalAt u (fun i => (A i).out) z := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp open_disk z hz
  exact ⟨r,1,hr,Eventually.of_forall fun i => ⟨(A i).dOut.mono hs,fun _ hw =>
    (in_disk.mp ((A i).sub ((A i).outTo (hs hw)))).le⟩⟩

lemma inner_normal (hz : z ∈ stable u (fun i => (A i).U)) :
    NormalAt u (fun i => (A i).inn) z := by
  obtain ⟨r,hr,hh⟩ := hz
  exact ⟨r,1,hr,hh.mono fun i hi => ⟨(A i).dIn.mono hi,fun _ hw =>
    (in_disk.mp ((A i).inTo (hi hw))).le⟩⟩

lemma region_sub (u : Ultrafilter ι) (A : ι → Atlas) :
    region u A ⊆ stable u (fun i => (A i).U) :=
  connectedComponentIn_subset _ _

lemma region_disk (u : Ultrafilter ι) (A : ι → Atlas) : region u A ⊆ disk := by
  intro x hx
  obtain ⟨i,hi⟩ := (stable_mem (region_sub u A hx)).exists
  exact (A i).sub hi

lemma region_open (u : Ultrafilter ι) (A : ι → Atlas) : IsOpen (region u A) :=
  (stable_open _ _).connectedComponentIn

lemma stable_out (u : Ultrafilter ι) (A : ι → Atlas)
    {a : ℝ} (ha : 0 < a) (h : ∀ i, 4*a ≤ ‖deriv (A i).out 0‖) (hz : z ∈ disk) :
    here u (fun i => (A i).out) z ∈ stable u (fun i => (A i).U) := by
  let c := 1/4 * (1-‖z‖^2)
  let d := (1-‖z‖)/(1+‖z‖)^3
  have hc : 0 < c := by unfold c; nlinarith [in_disk.mp hz,norm_nonneg z]
  have hd : 0 < d := div_pos (sub_pos.mpr (in_disk.mp hz)) (by positivity)
  have hp : 0 < c*d*a := by positivity
  let w := here u (fun i => (A i).out) z
  refine ⟨c*d*a,hp,?_⟩
  filter_upwards [(outer_normal u A hz).limit.eventually (ball_mem_nhds w hp)] with i hi
  have hm : d*(4*a) ≤ ‖deriv (A i).out z‖ :=
    (mul_le_mul_of_nonneg_left (h i) hd.le).trans
      (koebe_distortion_deriv (A i).dOut (A i).out_inj hz).1
  have ht : 2*(c*d*a) ≤ c*‖deriv (A i).out z‖ := by
    linarith [mul_le_mul_of_nonneg_left hm hc.le]
  intro x hx
  apply (A i).outTo.image_subset (koebe_quarter_ball_subset (A i).dOut (A i).out_inj hz ?_)
  change dist x ((A i).out z) < c*‖deriv (A i).out z‖
  change dist ((A i).out z) w < c*d*a at hi
  linarith [mem_ball.mp hx,dist_triangle x w ((A i).out z),dist_comm w ((A i).out z)]

structure ChartLimit (u : Ultrafilter ι) (A : ι → Atlas) (G : Atlas) : Prop where
  based : ∀ i, (A i).Centered
  lower : ∃ a : ℝ, 0 < a ∧ ∀ i, 4*a ≤ ‖deriv (A i).out 0‖
  center : G.Centered
  domain : G.U = region u A
  outer : G.out = here u (fun i => (A i).out)
  inner : G.inn = here u (fun i => (A i).inn)

theorem chart_limit (u : Ultrafilter ι) (A : ι → Atlas) (h : ∀ i, (A i).Centered)
    {B : ℝ} (hb : ∀ i, (A i).innerRadius ≤ B) : ∃ G, ChartLimit u A G := by
  have hB : 0 < B := by
    obtain ⟨i⟩ : Nonempty ι := Filter.nonempty_of_neBot (u : Filter ι)
    exact zero_lt_one.trans_le ((h i).rad_ge.trans (hb i))
  let a := (1/B)/4
  have ha : 0 < a := by unfold a; positivity
  have hl (i : ι) : 4*a ≤ ‖deriv (A i).out 0‖ := by
    rw [show 4*a = 1/B by unfold a; ring,div_le_iff₀ hB]
    exact (h i).inverse.symm.trans_le (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))
  let f := here u (fun i => (A i).out)
  let g := here u (fun i => (A i).inn)
  have hf0 : f 0 = 0 := by
    apply Tendsto.limUnder_eq
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (show (A i).out 0 = 0 from h i).symm)
  have hg0 : g 0 = 0 := by
    apply Tendsto.limUnder_eq
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).atZero.symm)
  have hf : DifferentiableOn ℂ f disk :=
    fun _ hz => (outer_normal u A hz).diff.differentiableWithinAt
  have hf' : MapsTo f disk (region u A) := by
    have hh : IsPreconnected (f '' disk) := isPreconnected_ball.image _ hf.continuousOn
    apply image_subset_iff.mp (hh.subset_connectedComponentIn ⟨0,zero_disk,hf0⟩ ?_)
    exact image_subset_iff.mpr (fun _ hz => stable_out u A ha hl hz)
  have hg : DifferentiableOn ℂ g (region u A) :=
    fun _ hz => (inner_normal (region_sub u A hz)).diff.differentiableWithinAt
  have hn (x : ℂ) (hx : x ∈ region u A) : ‖g x‖ ≤ 1 := by
    have hs := region_sub u A hx
    exact le_of_tendsto (inner_normal hs).limit.norm
      ((stable_mem hs).mono fun i hi => (in_disk.mp ((A i).inTo hi)).le)
  have hg' : MapsTo g (region u A) disk := by
    intro x hx
    apply in_disk.mpr
    by_contra! hh
    have hm : IsMaxOn (norm ∘ g) (region u A) x :=
      fun y hy => (hn y hy).trans hh
    have hz := hf' zero_disk
    rw [hf0] at hz
    have he : ‖g 0‖ = ‖g x‖ := norm_eqOn_of_isPreconnected_of_isMaxOn
      isPreconnected_connectedComponentIn (region_open u A) hg hx hm hz
    rw [hg0,norm_zero] at he
    linarith
  have h1 (x : ℂ) (hx : x ∈ disk) : g (f x) = x := by
    apply tendsto_nhds_unique
      ((inner_normal (region_sub u A (hf' hx))).moving (outer_normal u A hx).limit)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((A i).left x hx).symm)
  have h2 (x : ℂ) (hx : x ∈ region u A) : f (g x) = x := by
    have hs := region_sub u A hx
    apply tendsto_nhds_unique ((outer_normal u A (hg' hx)).moving (inner_normal hs).limit)
    exact tendsto_const_nhds.congr' ((stable_mem hs).mono fun i hi => ((A i).right x hi).symm)
  exact ⟨⟨_,f,g,region_open u A,region_disk u A,hf,hg,hf',hg',h1,h2⟩,
    h,⟨a,ha,hl⟩,hf0,rfl,rfl,rfl⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Physical caps in a sequence of domains with a conformal kernel. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {A H : ι → Atlas} {G K : Atlas} {x : ℂ}
  {U V : ι → Set ℂ} {S : Set ℂ}

def CommonCap (u : Ultrafilter ι) (U : ι → Set ℂ) (x : ℂ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in (u : Filter ι), ball x r ∩ disk ⊆ U i

lemma CommonCap.mono (hc : CommonCap u U x) (h : ∀ᶠ i in (u : Filter ι), U i ⊆ V i) :
    CommonCap u V x := by
  obtain ⟨r,hr,hh⟩ := hc
  exact ⟨r,hr,(hh.and h).mono fun _ hi => hi.1.trans hi.2⟩

lemma CommonCap.interior (hc : CommonCap u U x) : Cap (stable u U) x := by
  obtain ⟨r,hr,hh⟩ := hc
  exact ⟨r,hr,stable_of_open (isOpen_ball.inter open_disk) hh⟩

lemma cap_attach {V : Set ℂ} (h : Cap V x) (hs : S ⊆ connectedComponentIn V 0)
    (hd : S ⊆ disk) (hx : x ∈ closure S) : Cap (connectedComponentIn V 0) x := by
  obtain ⟨r,hr,hh⟩ := h
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp hx r hr
  have hc := (capp_conn x r).subset_connectedComponentIn
    ⟨mem_ball.mpr (by rwa [dist_comm]),hd hz⟩ hh
  rw [← connectedComponentIn_eq (hs hz)] at hc
  exact ⟨r,hr,hc⟩

lemma CommonCap.attach (hc : CommonCap u U x) (hd : S ⊆ disk)
    (hs : S ⊆ stable u (cell U)) (hx : x ∈ closure S) : CommonCap u (cell U) x := by
  obtain ⟨r,hr,hh⟩ := hc
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp hx r hr
  refine ⟨r,hr,?_⟩
  filter_upwards [hh,stable_mem (hs hz)] with i hi hj
  have ht := (capp_conn x r).subset_connectedComponentIn
    ⟨mem_ball.mpr (by rwa [dist_comm]),hd hz⟩ hi
  rwa [← connectedComponentIn_eq hj] at ht

namespace ChartLimit
variable (l : ChartLimit u A G)
include l

lemma contains : G.U ⊆ stable u (fun i => (A i).U) := l.domain ▸ region_sub u A

lemma encloses (hc : IsPreconnected S) (hz : 0 ∈ S)
    (hs : S ⊆ stable u (fun i => (A i).U)) : S ⊆ G.U := by
  rw [l.domain]
  exact hc.subset_connectedComponentIn hz hs

lemma mono (k : ChartLimit u H K) (h : ∀ᶠ i in (u : Filter ι), (A i).U ⊆ (H i).U) :
    G.U ⊆ K.U :=
  k.encloses G.isConn.isPreconnected l.center.zero (l.contains.trans (stable_mono h))

lemma whole (h : ∀ᶠ i in (u : Filter ι), (A i).U = disk) : G.U = disk :=
  Subset.antisymm G.sub (l.encloses isPreconnected_ball zero_disk
    (stable_of_open open_disk (h.mono fun _ hi => hi.ge)))

lemma innerRadius : Tendsto (fun i => (A i).innerRadius) u (𝓝 G.innerRadius) := by
  unfold Atlas.innerRadius
  rw [l.inner]
  exact (inner_normal (l.contains l.center.zero)).deriv_limit.norm

lemma rad_bound {B : ℝ} (h : ∀ i, (A i).innerRadius ≤ B) : G.innerRadius ≤ B :=
  le_of_tendsto l.innerRadius (Eventually.of_forall h)

lemma is_site (hx : x ∈ circ) (hc : CommonCap u (fun i => (A i).U) x)
    (hu : x ∈ closure G.U) : G.Site x := by
  refine ⟨hx,?_⟩
  rw [l.domain]
  exact cap_attach hc.interior l.domain.le G.sub hu

lemma site_motion (h : G.Site x) (hc : CommonCap u (fun i => (A i).U) x)
    {v : ι → ℂ} (hv : Tendsto v u (𝓝 x)) :
    Tendsto (fun i => (A i).reflected (v i)) u (𝓝 (G.reflected x)) ∧
    Tendsto (fun i => (A i).J (v i)) u (𝓝 (G.J x)) := by
  obtain ⟨r,hr,hh⟩ := hc
  obtain ⟨d,hd,hd'⟩ := exists_between (show 0 < min r 1 by positivity)
  have hn : NormalAt u (fun i => (A i).reflected) x := by
    refine ⟨d,2,hd,?_⟩
    filter_upwards [hh] with i hi
    exact (Atlas.site_chart (l.based i) h.circ hd (lt_min_iff.mp hd').2
      ((inter_subset_inter_left _ (ball_subset_ball (lt_min_iff.mp hd').1.le)).trans hi)).1
  have he : ∀ᶠ z in 𝓝[disk] x, Tendsto (fun i => (A i).reflected z) u (𝓝 (G.reflected z)) := by
    filter_upwards [h.cap.eventually] with z hz
    rw [G.refl_in hz,l.inner]
    have hs := l.contains hz
    exact (inner_normal hs).limit.congr' ((stable_mem hs).mono fun i hi => ((A i).refl_in hi).symm)
  obtain ⟨h1,h2⟩ := hn.unique h.circ h.diff he
  rw [Atlas.J,← h1,← h2]
  exact ⟨hn.moving hv,(hn.deriv_moving hv).norm⟩

end ChartLimit
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Open arcs excluded by the interval labels persist in the limit. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {A : ι → Atlas} {G : Atlas} {x : ℂ}

def ClearArc (u : Ultrafilter ι) (A : ι → Atlas) (x : ℂ) :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    ∀ᶠ i in (u : Filter ι), ∀ z ∈ circ, dist z x < 8*r → Free (A i).out z

lemma point_inj : Function.Injective point := Function.LeftInverse.injective coord_point

lemma point_avoid {p q : ℝ} (hx : x ∉ point '' Icc p q) :
    ∃ e : ℝ, 0 < e ∧ x ∉ point '' Icc (p-e) (q+e) := by
  by_cases hu : ∃ y, point y = x
  · obtain ⟨y,rfl⟩ := hu
    have ht : ¬ (p ≤ y ∧ y ≤ q) := fun h => hx ⟨y,h,rfl⟩
    rw [not_and_or] at ht
    rcases ht with h|h
    · refine ⟨(p-y)/2,by linarith,?_⟩
      rintro ⟨z,hz,he⟩
      obtain rfl := point_inj he
      linarith [hz.1]
    refine ⟨(y-q)/2,by linarith,?_⟩
    rintro ⟨z,hz,he⟩
    obtain rfl := point_inj he
    linarith [hz.2]
  exact ⟨1,one_pos,fun ⟨y,_,hy⟩ => hu ⟨y,hy⟩⟩

lemma clear_arc {P Q : ι → ℝ} {p q : ℝ}
    (hl : ∀ᶠ i in (u : Filter ι), label (A i) (Q i) (-P i))
    (hp : Tendsto P u (𝓝 p)) (hq : Tendsto Q u (𝓝 q)) (hx : x ∉ point '' Icc p q) :
    ClearArc u A x := by
  obtain ⟨e,he,hh⟩ := point_avoid hx
  have ho := (isCompact_Icc (a := p-e) (b := q+e)).image point_cont
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp ho.isClosed.isOpen_compl x hh
  obtain ⟨r,hr,hr'⟩ := exists_between (show 0 < min (d/8) 1 by positivity)
  obtain ⟨hr1,hr2⟩ := lt_min_iff.mp hr'
  refine ⟨r,hr,hr2,?_⟩
  filter_upwards [hl,hp.eventually (lt_mem_nhds (by linarith : p-e < p)),
    hq.eventually (gt_mem_nhds (by linarith : q < q+e))] with i hi h1 h2
  intro z hz h
  by_contra hn
  obtain ⟨t,ht,rfl⟩ := hi z hz hn
  rw [neg_neg] at ht
  exact hd' (mem_ball.mpr (by linarith) : point t ∈ ball x d)
    ⟨t,⟨h1.le.trans ht.1,ht.2.trans h2.le⟩,rfl⟩

namespace ChartLimit
variable (l : ChartLimit u A G)
include l

lemma free_limit (hx : x ∈ circ) (hc : ClearArc u A x) :
    Free G.out x ∧ NormalAt u (fun i => (A i).full) x ∧
      here u (fun i => (A i).full) x ∈ circ ∧
      Tendsto G.out (𝓝[disk] x) (𝓝 (here u (fun i => (A i).full) x)) := by
  obtain ⟨r,hr,hr',hh⟩ := hc
  obtain ⟨a,ha,hb⟩ := l.lower
  have hn : NormalAt u (fun i => (A i).full) x := ⟨r,2/a,hr,
    hh.mono fun i hi => (l.based i).arc_bound hx ha (hb i) hr hr' hi⟩
  have hu : here u (fun i => (A i).full) x ∈ circ := by
    rw [on_circ]
    apply tendsto_nhds_unique hn.limit.norm
    apply tendsto_const_nhds.congr'
    filter_upwards [hh] with i hi
    exact (((l.based i).arc_holo hx ha (hb i) hr hr' hi).2 x
      (mem_ball_self hr) |>.2.mpr (on_circ.mp hx)).symm
  have ht : Tendsto G.out (𝓝[disk] x) (𝓝 (here u (fun i => (A i).full) x)) := by
    apply (hn.diff.continuousAt.continuousWithinAt.tendsto (s := disk)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [l.outer]
    exact ((outer_normal u A hz).limit.congr' (f₂ := fun i => (A i).full z)
      (Eventually.of_forall fun i => ((A i).full_in hz).symm)).limUnder_eq
  exact ⟨by simpa only [Free,on_circ.mp hu] using ht.norm,hn,hu,ht⟩

lemma arc_site (hx : x ∈ circ) (hc : ClearArc u A x) :
    let w := here u (fun i => (A i).full) x
    CommonCap u (fun i => (A i).U) w ∧ G.Site w ∧ G.reflected w = x := by
  intro w
  obtain ⟨_,hn,hu,ht⟩ := l.free_limit hx hc
  obtain ⟨r,hr,hr',hh⟩ := hc
  have hcap : CommonCap u (fun i => (A i).U) w := by
    refine ⟨r/8,by positivity,?_⟩
    filter_upwards [hh,hn.limit.eventually (ball_mem_nhds w (by positivity : 0 < r/8))]
      with i hi hj
    rintro z ⟨hz,hz'⟩
    refine Atlas.cap_of_clear (l.based i) hx hr hr' hi ⟨mem_ball.mpr ?_,hz'⟩
    change dist ((A i).full x) w < r/8 at hj
    linarith [mem_ball.mp hz,dist_triangle z w ((A i).full x),dist_comm w ((A i).full x)]
  have := circ_nb hx
  have hsite : G.Site w := l.is_site hu hcap (mem_closure_of_tendsto ht
    (Eventually.mono self_mem_nhdsWithin fun _ hz => G.outTo hz))
  have he := hsite.diff.continuousAt.tendsto.comp ht
  refine ⟨hcap,hsite,tendsto_nhds_unique he ?_⟩
  apply (tendsto_id.mono_left (nhdsWithin_le_nhds (s := disk) (a := x))).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Function.comp_apply,G.refl_in (G.outTo hz),G.left z hz,id_eq]

lemma label_pass {P Q : ι → ℝ} {p q : ℝ}
    (hl : ∀ᶠ i in (u : Filter ι), label (A i) (Q i) (-P i))
    (hp : Tendsto P u (𝓝 p)) (hq : Tendsto Q u (𝓝 q)) : label G q (-p) := by
  intro z hz hn
  rw [neg_neg]
  by_contra h
  exact hn (l.free_limit hz (clear_arc hl hp hq
    (fun ⟨t,ht,he⟩ => h ⟨t,ht,he.symm⟩))).1

end ChartLimit
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Compactness of both orientations of a set of marks. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {M : ι → Marks} {X Y : ι → ℝ} {x y : ℝ}

def Tight (u : Ultrafilter ι) (M : ι → Marks) :=
  ∃ C : ℝ, ∀ᶠ i in (u : Filter ι), (M i).size ≤ C
def Confined (u : Ultrafilter ι) (M : ι → Marks) :=
  Tight u M ∧ Tight u (fun i => (M i).flip)

lemma Tight.limit (h : Tight u M) (hX : ∀ i, (X i)^2 ≤ (M i).size) :
    ∃ x, Tendsto X u (𝓝 x) := by
  obtain ⟨C,hc⟩ := h
  apply bounded_limit (M := C+1)
  filter_upwards [hc] with i hi
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [hX i,sq_nonneg (X i+1),sq_nonneg (X i-1)]

lemma Marks.bounds (m : Marks) :
    m.y^2 ≤ m.size ∧ m.v^2 ≤ m.size ∧ m.p^2 ≤ m.size ∧ m.q^2 ≤ m.size := by
  unfold size
  have hy := sq_nonneg m.y
  have hv := sq_nonneg m.v
  have hp := sq_nonneg m.p
  have hq := sq_nonneg m.q
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma separated (hx : Tendsto X u (𝓝 x)) (hy : Tendsto Y u (𝓝 y))
    (hne : ∀ i, X i ≠ Y i) {z : ℝ} (hh : Tendsto (fun i => swapCoord (Y i) (X i)) u (𝓝 z)) :
    x ≠ y := by
  have ht := hh.mul (hx.sub hy)
  have he : z*(x-y) = 1+x*y := by
    apply tendsto_nhds_unique ht
    apply ((hx.mul hy).const_add 1).congr'
    exact Eventually.of_forall fun i => (div_mul_cancel₀ _ (sub_ne_zero.mpr (hne i))).symm
  intro h
  rw [h,sub_self,mul_zero] at he
  nlinarith

lemma Confined.limits (h : Confined u M) (hm : ∀ i, Proper (M i)) :
    ∃ y v p q : ℝ, v < y ∧ y < p ∧ p ≤ q ∧
      Tendsto (fun i => (M i).y) u (𝓝 y) ∧ Tendsto (fun i => (M i).v) u (𝓝 v) ∧
      Tendsto (fun i => (M i).p) u (𝓝 p) ∧ Tendsto (fun i => (M i).q) u (𝓝 q) := by
  obtain ⟨y,hy⟩ := h.1.limit (X := fun i => (M i).y) fun i => (M i).bounds.1
  obtain ⟨v,hv⟩ := h.1.limit (X := fun i => (M i).v) fun i => (M i).bounds.2.1
  obtain ⟨p,hp⟩ := h.1.limit (X := fun i => (M i).p) fun i => (M i).bounds.2.2.1
  obtain ⟨q,hq⟩ := h.1.limit (X := fun i => (M i).q) fun i => (M i).bounds.2.2.2
  obtain ⟨_,hv'⟩ := h.2.limit (X := fun i => (M i).flip.v) fun i => (M i).flip.bounds.2.1
  obtain ⟨_,hp'⟩ := h.2.limit (X := fun i => (M i).flip.q) fun i => (M i).flip.bounds.2.2.2
  refine ⟨y,v,p,q,?_,?_,le_of_tendsto_of_tendsto hp hq
    (Eventually.of_forall fun i => (hm i).pq),hy,hv,hp,hq⟩
  · exact lt_of_le_of_ne (le_of_tendsto_of_tendsto hv hy
      (Eventually.of_forall fun i => (hm i).vy.le))
      (separated hv hy (fun i => (hm i).vy.ne) hv')
  exact lt_of_le_of_ne (le_of_tendsto_of_tendsto hy hp
    (Eventually.of_forall fun i => (hm i).yp.le))
    (separated hp hy (fun i => (hm i).yp.ne') hp').symm

lemma coord_cont {z : ℂ} (hz : z ≠ 1) : ContinuousAt coord z := by
  have hn : 1 + -z ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hz.symm
  exact continuous_re.continuousAt.comp ((port_diff hn).continuousAt.comp continuousAt_id.neg)

lemma point_limit {z : ℂ} (hz : z ≠ 1) (h : Tendsto (fun i => point (X i)) u (𝓝 z)) :
    Tendsto X u (𝓝 (coord z)) := by
  exact ((coord_cont hz).tendsto.comp h).congr' (Eventually.of_forall fun i => coord_point (X i))

structure MainLimit (u : Ultrafilter ι) (M : ι → Marks) (m : Marks) : Prop where
  R : Tendsto (fun i => (M i).R) u (𝓝 m.R)
  a : Tendsto (fun i => (M i).a) u (𝓝 m.a)
  b : Tendsto (fun i => (M i).b) u (𝓝 m.b)
  g : Tendsto (fun i => (M i).g) u (𝓝 m.g)
  y : Tendsto (fun i => (M i).y) u (𝓝 m.y)
  v : Tendsto (fun i => (M i).v) u (𝓝 m.v)

structure MarkLimit (u : Ultrafilter ι) (M : ι → Marks) (m : Marks) : Prop
    extends MainLimit u M m where
  p : Tendsto (fun i => (M i).p) u (𝓝 m.p)
  q : Tendsto (fun i => (M i).q) u (𝓝 m.q)

lemma left_limit (h : Tendsto X u (𝓝 x)) :
    Tendsto (fun i => leftLog (X i)) u (𝓝 (leftLog x)) :=
  (((h.pow 2).const_add 1).log (charge_positive x).ne').neg.div_const 2

lemma pair_limit (hx : Tendsto X u (𝓝 x)) (hy : Tendsto Y u (𝓝 y)) (h : x < y) :
    Tendsto (fun i => pairLog (X i) (Y i)) u (𝓝 (pairLog x y)) :=
  (((hy.sub hx).log (sub_ne_zero.mpr h.ne')).add (left_limit hx)).add (left_limit hy)

variable {m : Marks}
lemma MainLimit.value (h : MainLimit u M m) (hm : Proper m) (r : ℝ) :
    Tendsto (fun i => (M i).value r) u (𝓝 (m.value r)) := by
  have hr := (h.R.log hm.R.ne').const_mul (exponent r)
  have ha := ((h.a.log hm.a.ne').add (h.b.log hm.b.ne')).const_mul (5/8)
  have hg := (h.g.log hm.g.ne').const_mul (middle r)
  have hz := ((left_limit h.y).const_mul (3/4)).add
    (((left_limit h.v).add (pair_limit h.v h.y hm.vy)).const_mul (3*r/8))
  exact (((hr.add ha).add hg).add hz).rexp

lemma MarkLimit.penalty (h : MarkLimit u M m) (hm : Proper m) (L : ℝ) :
    Tendsto (fun i => (M i).penalty L) u (𝓝 (m.penalty L)) := by
  have hr := (h.R.log hm.R.ne').const_mul L
  have hv := (((left_limit h.y).add (left_limit h.v)).add (pair_limit h.v h.y hm.vy)).const_mul 12
  have hp := (((left_limit h.p).add (left_limit h.q)).add (pair_limit h.y h.p hm.yp)).add
    (pair_limit h.y h.q (hm.yp.trans_le hm.pq))
  exact (hr.sub hv).sub hp

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Simultaneous convergence at the three marked points. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {A H : ι → Atlas} {G K : Atlas}
  {z : ℂ} {Y V : ι → ℝ} {M : ι → Marks} {y v : ℝ}

structure Gate (u : Ultrafilter ι) (A : ι → Atlas) (G : Atlas) (z : ℂ) : Prop where
  site : G.Site z
  cap : CommonCap u (fun i => (A i).U) z

structure Access (u : Ultrafilter ι) (A : ι → Atlas) (G : Atlas) (Y V : ℝ) : Prop where
  first : Gate u A G 1
  second : Gate u A G (point Y)
  third : Gate u A G (point V)

lemma Gate.mono (h : Gate u A G z) (le : G.U ⊆ K.U)
    (hs : ∀ᶠ i in (u : Filter ι), (A i).U ⊆ (H i).U) : Gate u H K z :=
  ⟨⟨h.site.circ,h.site.cap.mono le⟩,h.cap.mono hs⟩

lemma Access.mono (h : Access u A G y v) (le : G.U ⊆ K.U)
    (hs : ∀ᶠ i in (u : Filter ι), (A i).U ⊆ (H i).U) : Access u H K y v :=
  ⟨h.first.mono le hs,h.second.mono le hs,h.third.mono le hs⟩

lemma coord_order {X W : ι → ℝ} {x w : ℝ}
    (hx : Tendsto X u (𝓝 x)) (hw : Tendsto W u (𝓝 w)) (hlt : ∀ i, X i < W i)
    (hn : point x ≠ point w) : x < w :=
  lt_of_le_of_ne (le_of_tendsto_of_tendsto hx hw (Eventually.of_forall fun i => (hlt i).le))
    (fun he => hn (congrArg point he))

namespace ChartLimit
variable (l : ChartLimit u A G)
include l

lemma capture {W : ι → ℂ} (hz : z ∈ circ) (hc : ClearArc u A z)
    (h : ∀ i, (A i).Site (W i))
    (he : Tendsto (fun i => (A i).reflected (W i)) u (𝓝 z)) :
    ∃ x : ℂ, Tendsto W u (𝓝 x) ∧ Gate u A G x ∧ G.reflected x = z := by
  obtain ⟨hcap,hs,hh⟩ := l.arc_site hz hc
  have ht := (l.free_limit hz hc).2.1.moving he
  exact ⟨_,ht.congr' (Eventually.of_forall fun i => (h i).full (l.based i)),⟨hs,hcap⟩,hh⟩

lemma pick {W : ι → ℝ} (h : ∀ i, (A i).Site (point (W i)))
    (hc : ClearArc u A (point y)) (h1 : G.reflected 1 = 1)
    (he : Tendsto (fun i => (A i).reflected (point (W i))) u (𝓝 (point y))) :
    ∃ x : ℝ, Tendsto W u (𝓝 x) ∧ Gate u A G (point x) ∧ G.reflected (point x) = point y := by
  obtain ⟨z,hz,hh,hi⟩ := l.capture (point_mem _) hc h he
  have hn : z ≠ 1 := fun h' => point_ne y (hi.symm.trans ((congrArg G.reflected h').trans h1))
  exact ⟨coord z,point_limit hn hz,by rwa [point_coord hh.site.circ hn],
    by rwa [point_coord hh.site.circ hn]⟩

lemma jacobians (h : ∀ i, Frame (A i) (Y i) (V i) (M i))
    (hy : Tendsto Y u (𝓝 y)) (hv : Tendsto V u (𝓝 v)) (g : Access u A G y v) :
    Tendsto (fun i => (M i).R) u (𝓝 G.innerRadius) ∧
    Tendsto (fun i => (M i).a) u (𝓝 (G.J 1)) ∧
    Tendsto (fun i => (M i).b) u (𝓝 (G.J (point y))) ∧
    Tendsto (fun i => (M i).g) u (𝓝 (G.J (point v))) := by
  have h1 := (l.site_motion g.first.site g.first.cap tendsto_const_nhds).2
  have h2 := (l.site_motion g.second.site g.second.cap
    (point_cont.continuousAt.tendsto.comp hy)).2
  have h3 := (l.site_motion g.third.site g.third.cap
    (point_cont.continuousAt.tendsto.comp hv)).2
  exact ⟨l.innerRadius.congr' (Eventually.of_forall fun i => (h i).innerRadius),
    h1.congr' (Eventually.of_forall fun i => (h i).jac),
    h2.congr' (Eventually.of_forall fun i => (h i).second.jac),
    h3.congr' (Eventually.of_forall fun i => (h i).third.jac)⟩

lemma recover (h : ∀ i, Frame (A i) (Y i) (V i) (M i))
    (ho : ∀ i, V i < Y i) (hc : Confined u M) :
    ∃ y v : ℝ, ∃ m : Marks, Tendsto Y u (𝓝 y) ∧ Tendsto V u (𝓝 v) ∧ v < y ∧
      Access u A G y v ∧ Frame G y v m ∧ MarkLimit u M m := by
  obtain ⟨t,s,p,q,hs,ht,hpq,hY,hV,hp,hq⟩ := hc.limits fun i => (h i).proper
  have hl := Eventually.of_forall (f := (u : Filter ι)) fun i => (h i).block
  have h1 : (1:ℂ) ∉ point '' Icc p q := fun ⟨x,_,hh⟩ => point_ne x hh
  have h2 (x : ℝ) (hx : x < p) : point x ∉ point '' Icc p q := by
    rintro ⟨z,hz,he⟩
    exact hx.not_ge ((point_inj he) ▸ hz.1)
  obtain ⟨z,hz,hg,he⟩ := l.capture (W := fun _ => 1) one_circ (clear_arc hl hp hq h1)
    (fun i => (h i).pin.site)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).pin.tip.symm))
  have hze : z = 1 := tendsto_nhds_unique hz tendsto_const_nhds
  subst z
  obtain ⟨y,hy,hgy,hey⟩ := l.pick (W := Y) (fun i => (h i).second.site)
    (clear_arc hl hp hq (h2 _ ht)) he
    ((point_cont.continuousAt.tendsto.comp hY).congr'
      (Eventually.of_forall fun i => (h i).second.image.symm))
  obtain ⟨v,hv,hgv,hev⟩ := l.pick (W := V) (fun i => (h i).third.site)
    (clear_arc hl hp hq (h2 _ (hs.trans ht))) he
    ((point_cont.continuousAt.tendsto.comp hV).congr'
      (Eventually.of_forall fun i => (h i).third.image.symm))
  have hn : point v ≠ point y := fun h' =>
    hs.ne (point_inj (hev.symm.trans ((congrArg G.reflected h').trans hey)))
  have g : Access u A G y v := ⟨hg,hgy,hgv⟩
  obtain ⟨hr,ha,hb,hg'⟩ := l.jacobians h hy hv g
  exact ⟨y,v,⟨G.innerRadius,G.J 1,G.J (point y),G.J (point v),t,s,p,q⟩,hy,hv,coord_order hv hy ho hn,g,
    ⟨⟨l.center,hg.site,he⟩,⟨hgy.site,hey,rfl⟩,⟨hgv.site,hev,rfl⟩,rfl,rfl,hs,ht,hpq,
      l.label_pass hl hp hq⟩,⟨⟨hr,ha,hb,hg',hY,hV⟩,hp,hq⟩⟩

end ChartLimit
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! A domain retaining access to the marks has positive limiting weight. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {A : ι → Atlas} {G : Atlas}
  {Y V : ι → ℝ} {M : ι → Marks} {y v : ℝ}

lemma Atlas.Site.injective {x w : ℂ} (hx : G.Site x) (hw : G.Site w)
    (hc : G.Centered) (he : G.reflected x = G.reflected w) : x = w :=
  (hx.full hc).symm.trans ((congrArg G.full he).trans (hw.full hc))

lemma ChartLimit.access_weight (l : ChartLimit u A G)
    (h : ∀ i, Frame (A i) (Y i) (V i) (M i))
    (hy : Tendsto Y u (𝓝 y)) (hv : Tendsto V u (𝓝 v)) (ho : v < y)
    (g : Access u A G y v) (r : ℝ) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun i => (M i).value r) u (𝓝 d) := by
  obtain ⟨hr,ha,hb,hg⟩ := l.jacobians h hy hv g
  have h1 : G.reflected 1 = 1 := by
    apply tendsto_nhds_unique (l.site_motion g.first.site g.first.cap tendsto_const_nhds).1
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).pin.tip.symm)
  have h2 (t : ℝ) (ht : G.Site (point t)) : G.reflected (point t) ≠ 1 :=
    fun he => point_ne t (ht.injective g.first.site l.center (he.trans h1.symm))
  let a := coord (G.reflected (point y))
  let b := coord (G.reflected (point v))
  have ht : Tendsto (fun i => (M i).y) u (𝓝 a) := by
    apply point_limit (h2 y g.second.site)
    exact (l.site_motion g.second.site g.second.cap
      (point_cont.continuousAt.tendsto.comp hy)).1.congr'
        (Eventually.of_forall fun i => (h i).second.image)
  have hs : Tendsto (fun i => (M i).v) u (𝓝 b) := by
    apply point_limit (h2 v g.third.site)
    exact (l.site_motion g.third.site g.third.cap
      (point_cont.continuousAt.tendsto.comp hv)).1.congr'
        (Eventually.of_forall fun i => (h i).third.image)
  have hba : b < a := by
    apply coord_order hs ht fun i => (h i).ord
    unfold a b
    rw [point_coord g.second.site.image (h2 _ g.second.site),
        point_coord g.third.site.image (h2 _ g.third.site)]
    exact fun he => ho.ne (point_inj (g.third.site.injective g.second.site l.center he))
  let m : Marks := ⟨G.innerRadius,G.J 1,G.J (point y),G.J (point v),a,b,a+1,a+1⟩
  have hm : Proper m := ⟨zero_lt_one.trans_le l.center.rad_ge,
    g.first.site.positive l.center,g.second.site.positive l.center,g.third.site.positive l.center,
    hba,lt_add_one a,le_rfl⟩
  have hh : MainLimit u M m := ⟨hr,ha,hb,hg,ht,hs⟩
  exact ⟨_,m.value_pos r,hh.value hm r⟩

lemma CommonCap.joint {α : Type} {C : ι → Finset α → Atlas} {J : Finset α} {z : ℂ}
    (h : ∀ j ∈ J, CommonCap u (fun i => (C i {j}).U) z) :
    CommonCap u (fun i => ambient (C i) J) z := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨1,one_pos,Eventually.of_forall fun _ _ hz =>
      ⟨hz.2,by simp⟩⟩
  | @insert j K _ ih =>
    obtain ⟨r,hr,hr'⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨d,hd,hd'⟩ := h j (Finset.mem_insert_self _ _)
    refine ⟨min r d,lt_min hr hd,?_⟩
    filter_upwards [hr',hd'] with i hi hj
    rintro x ⟨hx,hx'⟩
    have hh := lt_min_iff.mp (mem_ball.mp hx)
    refine ⟨hx',?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hj ⟨hh.2,hx'⟩
    exact (hi ⟨hh.1,hx'⟩).2 k hk

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Compactness of all intersections carrying nonvanishing normalized weight. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι α : Type} [Fintype α] {u : Ultrafilter ι} {B r : ℝ} {D : ι → Diagram α B}

def Controlled (u : Ultrafilter ι) (D : ι → Diagram α B) (r : ℝ) :=
  ∀ (J : Finset α) (d : ℝ), 0 < d →
    (∀ᶠ i in (u : Filter ι), d ≤ (D i).share r J) → Confined u (fun i => (D i).m J)

structure Sample (u : Ultrafilter ι) (D : ι → Diagram α B) (r : ℝ) where
  G : Finset α → Atlas
  w : Finset α → ℝ
  Y : ℝ
  V : ℝ
  Z : ℝ
  limit : ∀ J, ChartLimit u (fun i => (D i).A J) (G J)
  wt : ∀ J, Tendsto (fun i => (D i).share r J) u (𝓝 (w J))
  y : Tendsto (fun i => (D i).Y) u (𝓝 Y)
  v : Tendsto (fun i => (D i).V) u (𝓝 V)
  order : V < Y
  total : Tendsto (fun i => (D i).total r) u (𝓝 Z)
  positive : 0 < Z
  control : Controlled u D r

lemma weight_sum {w : Finset α → ℝ} (h : ∀ J, Tendsto (fun i => (D i).share r J) u (𝓝 (w J))) :
    ∑ J, w J = 1 := by
  apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun J _ => h J))
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((D i).share_sum r).symm)

omit [Fintype α] in
lemma weight_recapture (c : Controlled u D r) {J : Finset α} {w : ℝ}
    (h : Tendsto (fun i => (D i).share r J) u (𝓝 w)) (hp : 0 < w) :
    Confined u (fun i => (D i).m J) :=
  c J (w/2) (half_pos hp) (h.eventually (lt_mem_nhds (half_lt_self hp)) |>.mono fun _ hi => hi.le)

lemma Controlled.sample (c : Controlled u D r) : Nonempty (Sample u D r) := by
  choose G hl using fun J => chart_limit u (fun i => (D i).A J) (fun i => (D i).center J)
    (B := B) (fun i => ((D i).frame J).innerRadius.trans_le ((D i).bound J))
  have hs (J : Finset α) : ∃ w : ℝ, Tendsto (fun i => (D i).share r J) u (𝓝 w) := by
    obtain ⟨w,_,hw⟩ := compact_limit (u := u) (isCompact_Icc (a := (0:ℝ)) (b := 1))
      (f := fun i => (D i).share r J)
      (Eventually.of_forall fun i => ⟨(D i).share_nonneg _ _,(D i).share_le _ _⟩)
    exact ⟨w,hw⟩
  choose w hw using hs
  have he : ∃ J, 0 < w J := by
    by_contra! hn
    have hh := Finset.sum_nonpos (s := Finset.univ) fun J _ => hn J
    rw [weight_sum hw] at hh
    exact one_pos.not_ge hh
  obtain ⟨J,hJ⟩ := he
  obtain ⟨y,v,m,hy,hv,ho,_,hf,hm⟩ := (hl J).recover (fun i => (D i).frame J)
    (fun i => (D i).order) (weight_recapture c (hw J) hJ)
  have ht := (hm.toMainLimit.value hf.proper r).div (hw J) hJ.ne'
  refine ⟨G,w,y,v,m.value r / w J,hl,hw,hy,hv,ho,?_,div_pos (m.value_pos r) hJ,c⟩
  apply ht.congr'
  filter_upwards [(hw J).eventually (lt_mem_nhds hJ)] with i hi
  have hji := ((D i).share_pos r).mp hi
  change ((D i).m J).value r / (D i).share r J = _
  rw [Diagram.share,ite_eq_left hji,div_div_eq_mul_div,mul_comm,
    mul_div_cancel_right₀ _ ((D i).m J |>.value_pos r).ne']

namespace Sample
variable (s : Sample u D r) {J : Finset α}

def T := Finset.univ.filter fun J => 0 < s.w J

lemma mem : J ∈ s.T ↔ 0 < s.w J := by simp [T]

lemma active (h : J ∈ s.T) : ∀ᶠ i in (u : Filter ι), J ∈ (D i).T :=
  ((s.wt J).eventually (lt_mem_nhds (s.mem.mp h))).mono fun i hi => ((D i).share_pos r).mp hi

omit [Fintype α] in
lemma nonneg (J : Finset α) : 0 ≤ s.w J :=
  ge_of_tendsto (s.wt J) (Eventually.of_forall fun i => (D i).share_nonneg r J)

lemma zero (h : J ∉ s.T) : s.w J = 0 :=
  le_antisymm (not_lt.mp (mt s.mem.mpr h)) (s.nonneg J)

lemma recover (h : J ∈ s.T) : Access u (fun i => (D i).A J) (s.G J) s.Y s.V ∧
    ∃ m : Marks, Frame (s.G J) s.Y s.V m ∧ MarkLimit u (fun i => (D i).m J) m := by
  obtain ⟨y,v,m,hy,hv,_,ha,hf,hm⟩ := (s.limit J).recover (fun i => (D i).frame J)
    (fun i => (D i).order) (weight_recapture s.control (s.wt J) (s.mem.mp h))
  rw [← tendsto_nhds_unique hy s.y,← tendsto_nhds_unique hv s.v]
  exact ⟨ha,m,hf,hm⟩

omit [Fintype α] in
lemma mass (h : ∀ᶠ i in (u : Filter ι), J ∈ (D i).T) :
    Tendsto (fun i => ((D i).m J).value r) u (𝓝 (s.w J * s.Z)) := by
  apply ((s.wt J).mul s.total).congr'
  filter_upwards [h] with i hi
  rw [Diagram.share,ite_eq_left hi,div_mul_cancel₀ _ ((D i).total_pos r).ne']

lemma retain (h : ∀ᶠ i in (u : Filter ι), J ∈ (D i).T)
    (g : Access u (fun i => (D i).A J) (s.G J) s.Y s.V) : J ∈ s.T := by
  obtain ⟨d,hd,ht⟩ := (s.limit J).access_weight (fun i => (D i).frame J) s.y s.v s.order g r
  have he := tendsto_nhds_unique ht (s.mass h)
  exact s.mem.mpr (pos_of_mul_pos_left (hd.trans_eq he) s.positive.le)

lemma some : s.T.Nonempty := by
  by_contra! h
  have hh (J : Finset α) := s.zero (J := J) (by simp [h])
  have he := weight_sum s.wt
  simp [hh] at he

lemma empty : ∅ ∈ s.T := by
  obtain ⟨J,hJ⟩ := s.some
  have hs : ∀ᶠ i in (u : Filter ι), ((D i).A J).U ⊆ ((D i).A ∅).U :=
    Eventually.of_forall fun i => by rw [(D i).whole]; exact ((D i).A J).sub
  exact s.retain (Eventually.of_forall fun i => (D i).empty)
    ((s.recover hJ).1.mono ((s.limit J).mono (s.limit ∅) hs) hs)

lemma containment (h : J ∈ s.T) {j : α} (hj : j ∈ J) :
    ∀ᶠ i in (u : Filter ι), ((D i).A J).U ⊆ ((D i).A {j}).U :=
  (s.active h).mono fun i hi => (D i).cover J hi j hj

lemma links (h : J ∈ s.T) : enabled s.T J := by
  intro j hj
  have hs := s.containment h hj
  exact s.retain ((s.active h).mono fun i hi => (D i).links J hi j hj)
    ((s.recover h).1.mono ((s.limit J).mono (s.limit {j}) hs) hs)

end Sample
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end
