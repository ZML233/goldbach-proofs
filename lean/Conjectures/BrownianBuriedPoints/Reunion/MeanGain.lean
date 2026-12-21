import Conjectures.BrownianBuriedPoints.Reunion.Transport
import Conjectures.BrownianBuriedPoints.Reunion.Foundations

section

/-
SPDX-License-Identifier: Apache-2.0
The ends of the arc are tracked in real coordinates. No hypothesis on
the boundary of an obstacle is necessary.
-/
open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def point (x : ℝ) := -cay x
def label (A : Atlas) (c d : ℝ) := ∀ z ∈ circ, ¬Free A.out z →
    ∃ x ∈ Icc (-d) c, z = point x

lemma point_mem (x : ℝ) : point x ∈ circ := by
  rw [point,on_circ,norm_neg]; exact on_circ.mp (cay_real x)

lemma point_cont : Continuous point := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((cay_diff (z := (x:ℂ)) (cay_ne (by simp))).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).neg

lemma point_dist (x : ℝ) : dist (point x) 1 = 2/‖I+(x:ℂ)‖ := by
  have h := cay_ne (z := (x:ℂ)) (by simp)
  have he : point x - 1 = -(2*I)/(I+(x:ℂ)) := by unfold point cay; field_simp; ring
  rw [dist_eq_norm_sub,he,norm_div,norm_neg,norm_mul,Complex.norm_ofNat,norm_I,mul_one]

lemma point_ne (x : ℝ) : point x ≠ 1 := by
  apply dist_pos.mp
  rw [point_dist]
  exact div_pos two_pos (norm_pos_iff.mpr (cay_ne (by simp)))

lemma point_lb {x K : ℝ} (hx : |x| ≤ K) : 2/(1+K) ≤ dist (point x) 1 := by
  rw [point_dist]
  apply div_le_div_of_nonneg_left (by norm_num) (norm_pos_iff.mpr (cay_ne (by simp)))
  exact (norm_add_le _ _).trans (by rw [norm_I,Complex.norm_real,Real.norm_eq_abs]; linarith)

lemma point_port (x : ℝ) : port (-(point x)) = (x:ℂ) := by
  rw [point,neg_neg,port_cay (cay_ne (by simp))]

def coord (z : ℂ) := (port (-z)).re
lemma coord_point (x : ℝ) : coord (point x) = x := by
  rw [coord,point_port,Complex.ofReal_re]

lemma norm_port_real {w : ℂ} (hw : w ∈ circ) : ((port w).re:ℂ) = port w := by
  apply Complex.ext
  · simp
  rw [Complex.ofReal_im,port_im,on_circ.mp hw]; simp

lemma point_coord {z : ℂ} (hz : z ∈ circ) (hn : z ≠ 1) : point (coord z) = z := by
  have h : -z ∈ circ := by rwa [on_circ,norm_neg,← on_circ]
  rw [point,coord,norm_port_real h,cay_port (by
    rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (Ne.symm hn)),neg_neg]

lemma label_free {A : Atlas} {c d K R : ℝ} (hl : label A c d)
    (hc : c ≤ K) (hd : d ≤ K) (hr : 8*R ≤ 2/(1+K)) :
    ∀ z ∈ circ, dist z 1 < 8*R → Free A.out z := by
  intro z hz h
  by_contra hh
  obtain ⟨x,hx,rfl⟩ := hl z hz hh
  exact (not_lt.mpr (hr.trans (point_lb (abs_le.mpr
    ⟨(neg_le_neg hd).trans hx.1,hx.2.trans hc⟩)))) h

def tilt (e x : ℝ) := (x-e)/(1+x*e)

lemma twist_point {e x : ℝ} (h : 0 < 1+x*e) :
    conj (cay (e:ℂ))*point x = point (tilt e x) := by
  have hn : 1+(x:ℂ)*e ≠ 0 := by exact_mod_cast h.ne'
  have hx := cay_ne (z := (x:ℂ)) (by simp)
  have he := cay_ne (z := (e:ℂ)) (by simp)
  have he' : I-(e:ℂ) ≠ 0 := by
    intro h0
    have ht := congrArg Complex.im h0
    simp at ht
  have ht := cay_ne (z := (tilt e x:ℂ)) (by simp)
  rw [point,point,mul_neg,neg_inj]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp ((on_circ.mp (cay_real e)).trans_ne one_ne_zero))
  rw [← mul_assoc,circle_mul (cay_real e),one_mul]
  unfold cay
  rw [← mul_div_assoc,div_eq_div_iff hx ht]
  unfold tilt at ht ⊢
  push_cast at ht ⊢
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma tilt_mono {e x y : ℝ} (hx : 0 < 1+x*e) (hy : 0 < 1+y*e)
    (h : x ≤ y) : tilt e x ≤ tilt e y := by
  rw [tilt,tilt,div_le_div_iff₀ hx hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg e)]

lemma label_twist {A : Atlas} {c d e : ℝ} {x : ℂ} (hx : x ∈ circ) (hl : label A c d)
    (hc : 0 < 1+c*e) (hd : 0 < 1-d*e) :
    label (A.twist hx (cay_real e)) (tilt e c) (tilt (-e) d) := by
  intro z hz h
  have hu : cay (e:ℂ)*z ∈ circ := by
    rw [on_circ,norm_mul,on_circ.mp (cay_real e),on_circ.mp hz,one_mul]
  have hn : ¬Free A.out (cay (e:ℂ)*z) := by
    intro hfree
    apply h
    have ht : Tendsto (fun w => cay (e:ℂ)*w) (𝓝[disk] z) (𝓝[disk] (cay (e:ℂ)*z)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨(continuousAt_const.mul continuousAt_id).continuousWithinAt.tendsto,
        Eventually.mono self_mem_nhdsWithin fun _ hw => (circ_disk (cay_real e)).mpr hw⟩
    apply (hfree.comp ht).congr'
    apply Eventually.of_forall
    intro w
    change ‖A.out (cay _ * w)‖ = ‖conj x*A.out (cay (e:ℂ)*w)‖
    rw [norm_mul,norm_conj,on_circ.mp hx,one_mul]
  obtain ⟨v,hv,hve⟩ := hl _ hu hn
  have hd' : 0 < 1+(-d)*e := by linarith
  have hv' : 0 < 1+v*e := by
    rcases le_total 0 e with h|h
    · nlinarith [hv.1]
    nlinarith [hv.2]
  refine ⟨tilt e v,⟨?_,tilt_mono hv' hc hv.2⟩,?_⟩
  · rw [show -tilt (-e) d = tilt e (-d) by unfold tilt; ring]
    exact tilt_mono hd' hv' hv.1
  rw [← twist_point hv',← hve,circ_cancel' (cay_real e)]

lemma bad_limit {A : Atlas} {z : ℂ} (hn : ¬Free A.out z) :
    ∃ u : Ultrafilter ℂ, (u : Filter ℂ) ≤ 𝓝[disk] z ∧
      ∃ w ∈ disk, Tendsto A.out u (𝓝 w) := by
  rw [Free,tendsto_iff_ultrafilter] at hn
  push Not at hn
  obtain ⟨u,hu,hn⟩ := hn
  have hd : ∀ᶠ y in (u : Filter ℂ), A.out y ∈ closedBall (0:ℂ) 1 :=
    (show ∀ᶠ y in 𝓝[disk] z, A.out y ∈ closedBall (0:ℂ) 1 from
      Eventually.mono self_mem_nhdsWithin fun _ hy =>
        ball_subset_closedBall (A.sub (A.outTo hy))).filter_mono hu
  obtain ⟨w,hw,hw'⟩ := compact_limit (isCompact_closedBall 0 1) hd
  refine ⟨u,hu,w,in_disk.mpr ?_,hw'⟩
  rw [mem_closedBall,dist_zero_right] at hw
  exact lt_of_le_of_ne hw (fun he => hn (he ▸ hw'.norm))

lemma pull_bad {A : Atlas} {s : Height} {r : ℝ} {H : Hull r}
    (he : H.U = A.cutDomain s) {z : ℂ} (hz : z ∈ circ)
    (hn : ¬Free (A.after H he).out z) :
    ∃ y ∈ circ, ¬Free A.out y ∧ (r < ‖y-1‖ → z = H.reflected y) := by
  obtain ⟨u,hu,w,hw,hw'⟩ := bad_limit hn
  have hid : Tendsto id (u : Filter ℂ) (𝓝 z) :=
    tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  have hd : ∀ᶠ v in (u : Filter ℂ), v ∈ disk := hu self_mem_nhdsWithin
  have hcl : ∀ᶠ v in (u : Filter ℂ), H.out v ∈ closedBall (0:ℂ) 1 :=
    hd.mono fun _ hv => ball_subset_closedBall (H.sub (H.outTo hv))
  obtain ⟨y,hy,hy'⟩ := compact_limit (isCompact_closedBall 0 1) hcl
  rw [mem_closedBall,dist_zero_right] at hy
  have hat : Tendsto (A.out ∘ H.out) u (𝓝 (s.slit.out w)) := by
    apply ((s.slit.out_diff hw).continuousAt.tendsto.comp hw').congr'
    filter_upwards [hd] with v hv using A.after_cancel H he hv
  have hcy : y ∈ circ := by
    rw [on_circ]
    by_contra hh
    have hm := in_disk.mpr (lt_of_le_of_ne hy hh)
    have h1 := tendsto_nhds_unique ((A.out_diff hm).continuousAt.tendsto.comp hy') hat
    have h2 : y ∈ H.U := by
      rw [he]
      exact ⟨hm,show A.out y ∈ s.slit.U by rw [h1]; exact s.slit.outTo hw⟩
    have h3 : Tendsto id (u : Filter ℂ) (𝓝 (H.inn y)) := by
      apply ((H.in_diff h2).continuousAt.tendsto.comp hy').congr'
      filter_upwards [hd] with v hv using H.left v hv
    exact (in_disk.mp (H.inTo h2)).ne ((congrArg norm (tendsto_nhds_unique h3 hid)).trans
      (on_circ.mp hz))
  refine ⟨y,hcy,?_,?_⟩
  · intro hf
    have hy'' : Tendsto H.out u (𝓝[disk] y) := tendsto_nhdsWithin_iff.mpr
      ⟨hy',hd.mono fun _ hv => H.sub (H.outTo hv)⟩
    exact (in_disk.mp (s.slit.sub (s.slit.outTo hw))).ne
      (tendsto_nhds_unique hat.norm (hf.comp hy''))
  · intro hry
    have hoc : IsOpen {v : ℂ | r < ‖v-1‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have h3 : Tendsto id (u : Filter ℂ) (𝓝 (H.reflected y)) := by
      apply ((H.refl_holo.differentiableAt (hoc.mem_nhds hry)).continuousAt.tendsto.comp hy').congr'
      filter_upwards [hd] with v hv
      exact (H.refl_in (H.outTo hv)).trans (H.left _ hv)
    exact tendsto_nhds_unique hid h3

lemma hull_circ {r : ℝ} (H : Hull r) (x : ℝ) (hx : r < dist (point x) 1) :
    H.reflected (point x) ∈ circ := by
  rw [dist_eq_norm_sub] at hx
  obtain ⟨s,hs,h⟩ := H.far_cap hx
  exact on_circ.mpr (H.cap_norm (point_mem _) hs h)

lemma label_after {A : Atlas} {s : Height} {r : ℝ} {H : Hull r}
    (he : H.U = A.cutDomain s) {c d c' d' : ℝ} (hl : label A c d)
    (hh : ∀ x ∈ Icc (-d) c, r < dist (point x) 1 ∧ H.reflected (point x) ≠ 1 ∧
      coord (H.reflected (point x)) ∈ Icc (-d') c') :
    label (A.after H he) c' d' := by
  intro z hz hn
  obtain ⟨y,hy,hn',he'⟩ := pull_bad he hz hn
  obtain ⟨x,hx,rfl⟩ := hl y hy hn'
  obtain ⟨hx1,hx2,hx3⟩ := hh x hx
  rw [he' (by rwa [← dist_eq_norm_sub])]
  exact ⟨_,hx3,(point_coord (hull_circ H _ hx1) hx2).symm⟩

lemma full_at {A : Atlas} {z : ℂ} (hz : z ∈ circ) {G : ℂ → ℂ}
    (hc : ContinuousAt G z) (he : ∀ᶠ w in 𝓝[disk] z, G w = A.out w) :
    A.full z = G z := by
  rw [Atlas.full,doubled,ite_eq_left (on_circ.mp hz).le]
  exact extendFrom_eq (circ_closure hz) (hc.continuousWithinAt.tendsto.congr' he)

lemma full_tip {A : Atlas} {x y : ℂ} (hx : x ∈ circ) (hy : y ∈ circ)
    (ht : ContinuousAt (A.twist hx hy).full 1) (h : Tendsto A.inn (𝓝[A.U] x) (𝓝 y))
    (hc : x ∈ closure A.U) : (A.twist hx hy).full 1 = 1 := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hc
  let f := fun w => conj y * A.inn w
  have hf : Tendsto f (𝓝[A.U] x) (𝓝 1) := by
    have he : conj y * y = 1 := (mul_comm _ _).trans (circle_mul hy)
    simpa only [he] using h.const_mul (conj y)
  have hh : Tendsto ((A.twist hx hy).full ∘ f) (𝓝[A.U] x) (𝓝 1) := by
    have he : conj x * x = 1 := (mul_comm _ _).trans (circle_mul hx)
    have hi : Tendsto (fun w => conj x * w) (𝓝[A.U] x) (𝓝 1) := by
      rw [← he]
      exact (continuousAt_const.mul continuousAt_id).continuousWithinAt.tendsto
    apply hi.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hm := (circ_disk (circ_conj hy)).mpr (A.inTo hw)
    rw [Function.comp_apply,(A.twist hx hy).full_in (show f w ∈ disk from hm)]
    change conj x*w = conj x*A.out (y*(conj y*A.inn w))
    rw [circ_cancel hy,A.right _ hw]
  exact tendsto_nhds_unique (ht.tendsto.comp hf) hh

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

The change in endpoint coordinates under the small hull, uniformly
over a compact range of starting endpoints.
-/
open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma port_sub {z w : ℂ} (hz : 1+z ≠ 0) (hw : 1+w ≠ 0) :
    port z - port w = 2*I*(w-z)/((1+z)*(1+w)) := by
  unfold port
  field_simp
  ring

lemma arc_drag (x : ℝ) :
    2*I*(point x * ((1+point x)/(1-point x)))/((1-point x)*(1-point x)) =
      (drag x:ℂ) := by
  have h := cay_ne (z := (x:ℂ)) (by simp)
  have hn := sub_ne_zero.mpr (Ne.symm (point_ne x))
  have he : I*((1+point x)/(1-point x)) = (x:ℂ) := by
    simpa [port,sub_eq_add_neg] using point_port x
  have h1 : 4*point x/(1-point x)^2 = -(1+(x:ℂ)^2) := by
    conv_rhs => rw [← he,mul_pow,Complex.I_sq]
    field_simp
    ring
  rw [drag]
  push_cast
  rw [show 2*I*(point x*((1+point x)/(1-point x)))/((1-point x)*(1-point x)) =
      I*((1+point x)/(1-point x))*(4*point x/(1-point x)^2)/2 by ring,he,h1]
  ring

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {h : ι → ℝ} {C : ℝ}
    {A : ∀ i, Hull (C*h i)} {x : ι → ℝ} {b ξ : ℝ}

lemma shift_point (hd : Tendsto h l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < h i)
    (ht : Tendsto (fun i => (A i).tau/(h i)^2) l (𝓝 b)) (hb : 0 < b)
    (hx : Tendsto x l (𝓝 ξ)) :
    (∀ᶠ i in l, C*h i < dist (point (x i)) 1 ∧ (A i).reflected (point (x i)) ≠ 1) ∧
    Tendsto (fun i => (coord ((A i).reflected (point (x i))) - x i)/(A i).tau) l (𝓝 (drag ξ)) := by
  let f := fun i => point (x i)
  let g := fun i => (A i).reflected (f i)
  let z := point ξ
  have hz : z ≠ 1 := point_ne _
  have hf : Tendsto f l (𝓝 z) := point_cont.continuousAt.tendsto.comp hx
  have ht' : Tendsto (fun i => ((A i).tau:ℂ)/(h i:ℂ)^2) l (𝓝 (b:ℂ)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_pow] using ht.ofReal
  have ht1 := refl_exp_limit (A := A) hd hp hf hz ht'
  have hg : Tendsto g l (𝓝 z) := by
    have hv := (ht1.mul (hd.ofReal.pow 2)).add hf
    rw [Complex.ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] at hv
    apply hv.congr'
    filter_upwards [hp] with i hi
    have hn := Complex.ofReal_ne_zero.mpr hi.ne'
    dsimp only [g]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn),sub_add_cancel]
  have hne := hg.eventually_ne hz
  have hs : ∀ᶠ i in l, C*h i < dist (f i) 1 :=
    ((hd.const_mul C).eventually_lt (hf.dist tendsto_const_nhds)
      (by rw [mul_zero]; exact dist_pos.mpr hz))
  refine ⟨hs.and hne,?_⟩
  have hbn := Complex.ofReal_ne_zero.mpr hb.ne'
  have h2 : Tendsto (fun i => (g i-f i)/((A i).tau:ℂ)) l
      (𝓝 (z*((1+z)/(1-z)))) := by
    have hw := ht1.div ht' hbn
    rw [show z*((b:ℂ)*((1+z)/(1-z)))/(b:ℂ) = z*((1+z)/(1-z)) by field_simp] at hw
    apply hw.congr'
    filter_upwards [hp] with i hi
    have hn := Complex.ofReal_ne_zero.mpr hi.ne'
    dsimp only [Pi.div_apply,g]
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hn)]
  have hn := sub_ne_zero.mpr (Ne.symm hz)
  have h3 := (h2.const_mul (2*I)).div ((hg.const_sub 1).mul (hf.const_sub 1)) (mul_ne_zero hn hn)
  have h4 : Tendsto (fun i => (port (-(g i)) - port (-(f i)))/((A i).tau:ℂ)) l
      (𝓝 (drag ξ:ℂ)) := by
    rw [← arc_drag]
    apply h3.congr'
    filter_upwards [hne,hf.eventually_ne hz] with i hi hi'
    dsimp only [Pi.div_apply]
    rw [port_sub (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (Ne.symm hi))
      (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (Ne.symm hi'))]
    ring
  have h5 := Complex.continuous_re.continuousAt.tendsto.comp h4
  simpa only [Function.comp_def,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re,
    f,point_port,coord,g] using h5

lemma drag_mono {K t x y : ℝ} (ht : 0 < t) (ht' : t*(1+3*K^2) < 1)
    (hx : |x| ≤ K) (hy : |y| ≤ K) (h : x ≤ y) :
    x+drag x*t ≤ y+drag y*t := by
  have hu : x^2+y^2+x*y ≤ 3*K^2 := by
    nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self _)),
      sq_le_sq.mpr (hy.trans (le_abs_self _)),sq_nonneg (x-y)]
  have hv : 0 ≤ 1-(1+x^2+y^2+x*y)*t/2 := by nlinarith
  unfold drag
  linarith only [mul_nonneg (sub_nonneg.mpr h) hv]

lemma update_labels {K ε : ℝ} {B : ι → Atlas} {s : ι → Height} {c d : ι → ℝ}
    (he : ∀ i, (A i).U = (B i).cutDomain (s i))
    (hl : ∀ i, label (B i) (c i) (d i))
    (hc : ∀ i, |c i| ≤ K) (hd' : ∀ i, |d i| ≤ K)
    (hd : Tendsto h u (𝓝 0)) (hp : ∀ᶠ i in (u : Filter ι), 0 < h i)
    (ht : Tendsto (fun i => (A i).tau/(h i)^2) u (𝓝 b)) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ i in (u : Filter ι), label ((B i).after (A i) (he i))
      (c i + (drag (c i)+ε)*(A i).tau) (d i + (drag (d i)+ε)*(A i).tau) := by
  have ht0 : Tendsto (fun i => (A i).tau) u (𝓝 0) := by
    have hx := ht.mul (hd.pow 2)
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hx
    apply hx.congr'
    filter_upwards [hp] with i hi
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hi.ne')
  have ht1 : ∀ᶠ i in (u : Filter ι), 0 < (A i).tau := by
    filter_upwards [ht.eventually (lt_mem_nhds hb),hp] with i hi hpi
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hpi)).mp hi
  have ht2 : ∀ᶠ i in (u : Filter ι), (A i).tau * (1+3*K^2) < 1 :=
    (ht0.mul_const _).eventually (gt_mem_nhds (by simp))
  have he' : ∀ᶠ i in (u : Filter ι), ∀ v ∈ Icc (-d i) (c i),
      C*h i < dist (point v) 1 ∧ (A i).reflected (point v) ≠ 1 ∧
      coord ((A i).reflected (point v)) ∈
      Icc (-(d i+(drag (d i)+ε)*(A i).tau)) (c i+(drag (c i)+ε)*(A i).tau) := by
    apply ultra_forall
    intro x hx
    have hk : ∀ᶠ i in (u : Filter ι), |x i| ≤ K := by
      filter_upwards [hx] with i hi
      exact abs_le.mpr ⟨(neg_le_neg ((le_abs_self _).trans (hd' i))).trans hi.1,
        hi.2.trans ((le_abs_self _).trans (hc i))⟩
    obtain ⟨v,hv⟩ := bounded_limit (u := u) (f := x) (M := K) (by simpa)
    obtain ⟨h1,h2⟩ := shift_point hd hp ht hb hv
    have hs : Tendsto (fun i => drag (x i)) u (𝓝 (drag v)) :=
      (show Continuous drag by unfold drag; fun_prop).continuousAt.tendsto.comp hv
    have h3 := (h2.sub hs).abs
    rw [sub_self,abs_zero] at h3
    filter_upwards [h1,h3.eventually (gt_mem_nhds hε),ht1,ht2,hx,hk] with i hne hh hi ht' hxi hki
    have hdg := drag_mono hi ht' (show |-d i| ≤ K by rw [abs_neg]; exact hd' i) hki hxi.1
    have hcg := drag_mono hi ht' hki (hc i) hxi.2
    rw [show drag (-d i) = -drag (d i) by unfold drag; ring] at hdg
    obtain ⟨hl',hr'⟩ := abs_lt.mp hh
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hi] at hr'
    rw [lt_sub_iff_add_lt,lt_div_iff₀ hi] at hl'
    exact ⟨hne.1,hne.2,by constructor <;> linarith⟩
  filter_upwards [he'] with i hi using label_after (he i) (hl i) hi

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

A channel step records the inclusion of the new embedding in the old
one and the exact ratio of their conformal radii.
-/
open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

namespace Height
variable (s : Height)

def e (k : ℝ) := k*s.d/s.b
def stepMap (k : ℝ) := s.slit.twist one_circ (cay_real (s.e k))

lemma step_val (k : ℝ) (z : ℂ) : (s.stepMap k).out z = s.slit.out (cay (s.e k)*z) := by
  simp [stepMap,Atlas.twist]

lemma step_zero (k : ℝ) : (s.stepMap k).out 0 = 0 := by
  rw [s.step_val,mul_zero,s.pole_out]

lemma step_deriv (k : ℝ) : ‖deriv (s.stepMap k).out 0‖ = 1-s.d^2 := by
  rw [stepMap,s.slit.twist_deriv,s.pole_deriv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr s.sq_lt)]

end Height

structure Lane where
  A : Atlas
  c : ℝ
  d : ℝ
  pos : 0 < c+d
  tip : A.full 1 = 1
  ends : label A c d

def Link (A B : Atlas) (s : Height) (k t : ℝ) :=
  ∃ f : ℂ → ℂ, MapsTo f disk disk ∧ f 0 = 0 ∧ DifferentiableAt ℂ f 0 ∧
    ‖deriv f 0‖ = t ∧ (∀ z ∈ disk, (s.stepMap k).out (B.out z) = A.out (f z)) ∧
    (∀ z ∈ disk, (s.stepMap k).out z ∈ A.U → z ∈ B.U) ∧
    (∀ z ∈ disk, z ∉ A.U → z ∈ (s.stepMap k).U)

lemma link_omits {A B : Atlas} {s : Height} {k t a : ℝ} (h : Link A B s k t)
    (hn : A.Omits a) : B.Omits a := by
  obtain ⟨f,hf,_,_,_,he,_⟩ := h
  intro z hz
  have hu := B.sub (B.outTo hz)
  have hb := norm_le_norm_of_mapsTo_ball (s.stepMap k).dOut
    (fun _ hw => ball_subset_closedBall ((s.stepMap k).sub ((s.stepMap k).outTo hw)))
    (s.step_zero k) (in_disk.mp hu)
  rw [he _ hz] at hb
  exact (hn _ (hf hz)).trans hb

lemma tip_of_label {A : Atlas} {a c d : ℝ} (ha : 0 < a) (hn : A.Omits a)
    (hl : label A c d) : ContinuousAt A.full 1 := by
  let K := max |c| |d|
  have hK : 0 ≤ K := (abs_nonneg c).trans (le_max_left _ _)
  obtain ⟨R,hR,hR'⟩ := exists_between (show 0 < min 1 ((2/(1+K))/8) by positivity)
  rw [lt_min_iff] at hR'
  have hf := label_free hl ((le_abs_self c).trans (le_max_left |c| |d|))
    ((le_abs_self d).trans (le_max_right |c| |d|))
    (by linarith [hR'.2] : 8*R ≤ 2/(1+K))
  exact ((A.full_holo ha hn hR hR'.1 hf).1.differentiableAt
    (ball_mem_nhds 1 hR)).continuousAt

lemma point_tip {A : Atlas} {z : ℂ} (hz : z ∈ circ) {r : ℝ} (hr : 0 < r)
    (hs : ball z (2*r) ∩ disk ⊆ A.U) :
    Tendsto A.inn (𝓝[A.U] z) (𝓝 (A.reflected z)) ∧ z ∈ closure A.U := by
  constructor
  · apply (A.cap_holo hz hr hs).continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw using A.refl_in hw
  exact closure_mono hs (isOpen_ball.inter_closure ⟨mem_ball_self (by positivity),circ_closure hz⟩)

lemma cap_at {A : Atlas} {x : ℝ} {r : ℝ} (_hr : 0 < r)
    (hs : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U) (hx : |x| < r) :
    A.chart x ∈ circ ∧ Tendsto A.inn (𝓝[A.U] (cay x)) (𝓝 (A.chart x)) ∧
    cay x ∈ closure A.U := by
  have h1 := cay_dist (v := (x:ℂ)) (by simp)
  rw [Complex.norm_real,Real.norm_eq_abs] at h1
  let u := (2*r-dist (cay x) 1)/2
  have hu : 0 < u := by unfold u; linarith
  have hc : ball (cay x) (2*u) ∩ disk ⊆ A.U := by
    rintro z ⟨hz,hz'⟩
    apply hs
    refine ⟨?_,hz'⟩
    rw [mem_ball] at hz ⊢
    unfold u at hz
    linarith [dist_triangle z (cay x) 1]
  exact ⟨on_circ.mpr (A.cap_norm (cay_real x) hu hc),point_tip (cay_real x) hu hc⟩

lemma hull_deriv {r : ℝ} (H : Hull r) : ‖deriv H.out 0‖ = H.scale⁻¹ := by
  have ht := H.deriv_inv H.zero_mem
  rw [H.at_zero,H.normalized,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H.scale_pos] at ht
  exact eq_inv_of_mul_eq_one_left ht

lemma link_after {A : Atlas} {s : Height} {r : ℝ} {H : Hull r} (he : H.U = A.cutDomain s)
    {ρ : ℝ} (hd' : s.d < ρ) (hcap : ball (1:ℂ) (2*ρ) ∩ disk ⊆ A.U)
    (k e : ℝ) :
    Link A ((A.after H he).twist (cay_real (s.e k)) (cay_real e)) s k H.scale⁻¹ := by
  let y := cay (e:ℂ)
  have hy : y ∈ circ := cay_real e
  have hd := (H.out_diff zero_disk).hasDerivAt.comp_of_eq (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).const_mul y) (by simp)
  refine ⟨H.out ∘ (fun z => y*z), fun _ hz => H.sub (H.outTo ((circ_disk hy).mpr hz)),
    by simp [H.center],hd.differentiableAt,?_,?_,?_,?_⟩
  · rw [hd.deriv,mul_one,norm_mul,on_circ.mp hy,mul_one,hull_deriv]
  · intro z hz
    rw [s.step_val]
    change s.slit.out (cay (s.e k)*(conj (cay (s.e k))*(A.after H he).out (y*z))) = _
    rw [circ_cancel (cay_real _)]
    exact A.after_cancel H he ((circ_disk hy).mpr hz)
  · intro z hz hh
    rw [s.step_val] at hh
    exact ⟨(circ_disk (cay_real _)).mpr hz,hh⟩
  intro z hz h
  change (1:ℂ)*z ∈ s.slit.U
  rw [one_mul]
  refine ⟨hz,?_⟩
  change port z ∈ off s.d
  by_contra hno
  have hv := port_maps hz
  have he' : (port z).re = 0 ∧ (port z).im ≤ s.d := by
    simp only [off,mem_ofPred_eq,hv,true_and,not_or,not_not,not_lt] at hno
    exact hno
  have hx : port z = ((port z).im:ℂ)*I := by apply Complex.ext <;> simp [he'.1]
  have h1 : ‖port z‖ ≤ s.d := by
    rw [hx,norm_mul,norm_I,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (show 0 < (port z).im from hv),mul_one]
    exact he'.2
  have h2 := cay_dist (v := port z) (show 0 < (port z).im from hv).le
  rw [cay_port (port_ne hz)] at h2
  exact h (hcap ⟨mem_ball.mpr (by linarith),hz⟩)

structure Trial (W : Window) where
  L : Lane
  s : Height
  good : W.Mark L.A
  small : W.Small s.d
  H : Hull (W.C*s.d)
  same : H.U = L.A.cutDomain s

namespace Trial
variable {W : Window} (P : Trial W)

def B := P.L.A.after P.H P.same
def pair := P.good.pair P.s P.small P.same
def e (k : ℝ) := (port (P.B.chart (P.s.e k))).re
def moved (k : ℝ) := P.B.twist (cay_real (P.s.e k)) (cay_real (P.e k))
lemma link (k : ℝ) : Link P.L.A (P.moved k) P.s k P.H.scale⁻¹ :=
  link_after P.same (by linarith [P.small.lt,W.rpos]) P.good.cap k (P.e k)

lemma cap : ball (1:ℂ) (2*(W.r/8)) ∩ disk ⊆ P.B.U := by
  rintro z ⟨hz,hz'⟩
  have h1 := port_dist (lt_trans (mem_ball.mp hz) (by linarith [W.rlt]))
  refine ⟨hz',?_⟩
  change cay (P.s.push (port z)) ∈ P.L.A.U
  exact upper_cap W.rpos P.good.cap (P.s.push_off (port_maps hz')).1
    (by linarith [mem_ball.mp hz,P.s.push_norm (port z),P.small.lt,W.rpos])

lemma driver_mem {k : ℝ} (hk : |P.s.e k| < W.r/8) :
    P.B.chart (P.s.e k) ∈ circ := (cap_at (by linarith [W.rpos]) P.cap hk).1

lemma return_tip {k : ℝ} (hk : |P.s.e k| < W.r/8)
    (hne : 1+P.B.chart (P.s.e k) ≠ 0) {c d : ℝ} (hl : label (P.moved k) c d) :
    (P.moved k).full 1 = 1 := by
  obtain ⟨hm,ht,hc⟩ := cap_at (show 0 < W.r/8 by linarith [W.rpos]) P.cap hk
  have he : cay (P.e k) = P.B.chart (P.s.e k) := by
    rw [e,norm_port_real hm,cay_port hne]
  have hcont := tip_of_label W.apos (link_omits (P.link k) P.good.omits) hl
  exact full_tip (cay_real _) (cay_real _) hcont (by rw [he]; exact ht) hc

end Trial

variable {ι : Type*} {u : Ultrafilter ι} {W : Window} {P : ι → Trial W}

lemma height_limit {s : ι → Height} (h : Tendsto (fun i => (s i).d) u (𝓝 0)) :
    Tendsto (fun i => (s i).b) u (𝓝 1) := by
  have he := ((h.pow 2).const_sub 1).sqrt
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,Real.sqrt_one] at he
  apply he.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [← (s i).b_eq,Real.sqrt_sq (s i).b_pos.le]

lemma e_limit {s : ι → Height} (h : Tendsto (fun i => (s i).d) u (𝓝 0)) (k : ℝ) :
    Tendsto (fun i => (s i).e k) u (𝓝 0) ∧
    Tendsto (fun i => (((s i).e k):ℂ)/((s i).d:ℂ)) u (𝓝 (k:ℂ)) := by
  have hb := height_limit h
  refine ⟨by simpa only [Height.e,mul_zero,zero_div,Pi.div_def] using
    (h.const_mul k).div hb one_ne_zero,?_⟩
  have ht := (tendsto_const_nhds (x := (k:ℂ))).div hb.ofReal (by simp)
  rw [Complex.ofReal_one,div_one] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  have hn := Complex.ofReal_ne_zero.mpr (s i).pos.ne'
  simp only [Pi.div_apply]
  have hb' := (s i).b_ne
  unfold Height.e
  push_cast
  field_simp

structure Flow (P : ι → Trial W) (u : Ultrafilter ι) where
  h : Tendsto (fun i => (P i).s.d) u (𝓝 0)
  a : ℂ
  ha : Tendsto (fun i => deriv (P i).pair.Z 0) u (𝓝 a)
  an : a ≠ 0
  q : ℝ
  pos : 0 < q
  eq : (q:ℂ) = -(a^2)/4
  ht : Tendsto (fun i => (P i).H.tau/(P i).s.d^2) u (𝓝 q)

lemma flow_exists (h : Tendsto (fun i => (P i).s.d) u (𝓝 0)) : Nonempty (Flow P u) := by
  obtain ⟨a,ha,ham⟩ := TwoCharts.deriv_limit W.Tpos (fun i => (P i).pair) u
  have hn := norm_pos_iff.mp (W.mpos.trans_le ham)
  have ht := TwoCharts.q_limit W.Tpos W.mpos (P := fun i => (P i).pair) h ha
  change Tendsto (fun i => ((P i).H.tau:ℂ)/((P i).s.d:ℂ)^2) u (𝓝 (-(a^2)/4)) at ht
  let q := (-(a^2)/4).re
  have ht' : Tendsto (fun i => (P i).H.tau/(P i).s.d^2) u (𝓝 q) := by
    simpa only [q,Function.comp_def,← Complex.ofReal_pow,Complex.div_ofReal_re,ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp ht
  have he : (q:ℂ) = -(a^2)/4 :=
    tendsto_nhds_unique (by simpa only [ofReal_div,ofReal_pow] using ht'.ofReal) ht
  have hq : 0 < q := by
    have hk := ge_of_tendsto ht' (Eventually.of_forall fun i =>
      div_nonneg (P i).H.tau_nonneg (sq_nonneg _))
    apply lt_of_le_of_ne hk
    intro hh
    rw [← hh,ofReal_zero] at he
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hn)) (by norm_num : (4:ℂ) ≠ 0) he.symm
  exact ⟨⟨h,a,ha,hn,q,hq,he,ht'⟩⟩

namespace Flow
variable (F : Flow P u)
include F

lemma tau : Tendsto (fun i => (P i).H.tau) u (𝓝 0) := by
  have ht := F.ht.mul (F.h.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero 2 (P i).s.pos.ne')

lemma tau_pos : ∀ᶠ i in (u : Filter ι), 0 < (P i).H.tau := by
  filter_upwards [F.ht.eventually (lt_mem_nhds F.pos)] with i hi
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos (P i).s.pos)).mp hi

lemma evaluate {k : ℝ} (hk : k^2 = 3/2) :
    Tendsto (fun i => (P i).B.chart ((P i).s.e k)) u (𝓝 1) ∧
    Tendsto (fun i => (port ((P i).B.chart ((P i).s.e k)) +
        I*deriv (P i).pair.Z 0*((P i).s.e k:ℂ)/2) / ((P i).s.d:ℂ)^2) u (𝓝 0) := by
  have hkc : (k:ℂ)^2 = 3/2 := by simpa using congrArg (fun x : ℝ => (x:ℂ)) hk
  have hkn : k ≠ 0 := by intro h; rw [h] at hk; norm_num at hk
  obtain ⟨hw,hk'⟩ := e_limit F.h k
  have hw' : Tendsto (fun i => ((P i).s.e k:ℂ)) u (𝓝 0) := by simpa using hw.ofReal
  have hn : ∀ᶠ i in (u : Filter ι), ((P i).s.e k:ℂ) ≠ 0 :=
    Eventually.of_forall fun i => ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero hkn (P i).s.pos.ne') (P i).s.b_pos.ne')
  have he := TwoCharts.lift_limit (P := fun i => (P i).pair) W.Tpos W.mpos F.h
    F.ha F.an hw' hn hk' hkc
  refine ⟨?_,TwoCharts.port_limit (P := fun i => (P i).pair) W.Tpos W.mpos F.h
    F.ha F.an hw' hn hk' hkc⟩
  have ht := ((he.mul (F.h.ofReal.pow 2)).add (F.ha.mul hw')).add_const 1
  rw [Complex.ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,
    zero_add,zero_add] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  have hd := ofReal_ne_zero.mpr (P i).s.pos.ne'
  change (_ / ((P i).s.d:ℂ)^2)*((P i).s.d:ℂ)^2 + _ + 1 = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hd),sub_add_cancel,sub_add_cancel]
  rfl

lemma driver_small {k : ℝ} (hk : k^2 = 3/2) :
    ∀ᶠ i in (u : Filter ι), |(P i).s.e k| < W.r/8 ∧
      1+(P i).B.chart ((P i).s.e k) ≠ 0 ∧
      ((P i).e k:ℂ) = port ((P i).B.chart ((P i).s.e k)) := by
  have h0 := (e_limit F.h k).1.abs
  rw [abs_zero] at h0
  filter_upwards [h0.eventually (gt_mem_nhds (show 0 < W.r/8 by linarith [W.rpos])),
    ((F.evaluate hk).1.const_add 1).eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)]
    with i hi hi'
  exact ⟨hi,hi',norm_port_real ((P i).driver_mem hi)⟩

lemma e_zero {k : ℝ} (hk : k^2 = 3/2) : Tendsto (fun i => (P i).e k) u (𝓝 0) := by
  have ht := (port_diff (by norm_num : (1:ℂ)+1 ≠ 0)).continuousAt.tendsto.comp (F.evaluate hk).1
  rw [port_one] at ht
  simpa only [zero_re,Function.comp_def,Trial.e] using Complex.continuous_re.continuousAt.tendsto.comp ht

lemma e_ratio {k : ℝ} (hk : k^2 = 3/2) :
    Tendsto (fun i => ((P i).e k:ℂ)/((P i).s.d:ℂ)) u (𝓝 (-(I*F.a*(k:ℂ)/2))) := by
  have he := (((F.evaluate hk).2.mul F.h.ofReal).sub
    (((F.ha.const_mul I).mul (e_limit F.h k).2).div_const 2))
  rw [zero_mul,zero_sub] at he
  apply he.congr'
  filter_upwards [F.driver_small hk] with i hi
  have hd := ofReal_ne_zero.mpr (P i).s.pos.ne'
  rw [hi.2.2]
  field_simp
  ring

lemma e_speed {k : ℝ} (hk : k^2 = 3/2) :
    Tendsto (fun i => Real.sqrt ((P i).e k ^2/(P i).H.tau)) u (𝓝 variance) := by
  have h0 : Tendsto (fun i => ((P i).H.tau:ℂ)/((P i).s.d:ℂ)^2) u (𝓝 (F.q:ℂ)) := by
    simpa only [ofReal_div,ofReal_pow] using F.ht.ofReal
  have ht := ((F.e_ratio hk).pow 2).div h0 (ofReal_ne_zero.mpr F.pos.ne')
  have hkc : (k:ℂ)^2 = 3/2 := by simpa using congrArg (fun x : ℝ => (x:ℂ)) hk
  have he : (-(I*F.a*(k:ℂ)/2))^2/(F.q:ℂ) = ((3/2:ℝ):ℂ) := by
    rw [F.eq,neg_sq,div_pow,mul_pow,mul_pow,I_sq,hkc]
    have hn := F.an
    push_cast
    field_simp
    ring
  rw [he] at ht
  have ht' : Tendsto (fun i => (((P i).e k ^2/(P i).H.tau:ℝ):ℂ)) u (𝓝 ((3/2:ℝ):ℂ)) := by
    apply ht.congr'
    apply Eventually.of_forall
    intro i
    simp only [Pi.div_apply,Complex.ofReal_div,Complex.ofReal_pow,div_pow]
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (P i).s.pos.ne')) _ _
  have h := Complex.continuous_re.continuousAt.tendsto.comp ht'
  simp only [Function.comp_def,ofReal_re] at h
  exact h.sqrt

lemma e_mean :
    Tendsto (fun i => ((P i).e variance+(P i).e (-variance))/(P i).H.tau) u (𝓝 0) := by
  have hn : (-variance)^2 = 3/2 := by rw [neg_sq,variance_sq]
  have h0 : Tendsto (fun i => ((P i).H.tau:ℂ)/((P i).s.d:ℂ)^2) u (𝓝 (F.q:ℂ)) := by
    simpa only [ofReal_div,ofReal_pow] using F.ht.ofReal
  have ht := (((F.evaluate variance_sq).2.add (F.evaluate hn).2).div h0
    (Complex.ofReal_ne_zero.mpr F.pos.ne'))
  rw [add_zero,zero_div] at ht
  have he : Tendsto (fun i => ((((P i).e variance+(P i).e (-variance))/(P i).H.tau:ℝ):ℂ))
      u (𝓝 0) := by
    apply ht.congr'
    filter_upwards [F.driver_small variance_sq,F.driver_small hn] with i hi hi'
    simp only [Pi.div_apply,Complex.ofReal_div,Complex.ofReal_add,hi.2.2,hi'.2.2]
    rw [← add_div,div_div_div_cancel_right₀
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (P i).s.pos.ne'))]
    rw [show (P i).s.e (-variance) = -(P i).s.e variance by unfold Height.e; ring,
      Complex.ofReal_neg]
    congr 1
    ring
  simpa only [zero_re,Function.comp_def,ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp he

end Flow
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

The lower bound on the mean of the two channel weights. The same
step works simultaneously on every channel above a fixed cutoff.
-/
open Set Metric Filter
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def bumped (x ε t : ℝ) := x + (drag x+ε)*t
def payoff (c d e δ t : ℝ) := 1+(c-d)*e/3-δ*t

lemma signed_speed {e t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, s^2 = t ∧ Real.sqrt (e^2/t)*s = e := by
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have h := Real.sqrt_pos.mpr ht
  rcases le_total 0 e with he|he
  · exact ⟨Real.sqrt t,Real.sq_sqrt ht.le,by rw [abs_of_nonneg he,div_mul_cancel₀ _ h.ne']⟩
  exact ⟨-Real.sqrt t,by rw [neg_sq,Real.sq_sqrt ht.le],
    by rw [abs_of_nonpos he,mul_neg,div_mul_cancel₀ _ h.ne',neg_neg]⟩

lemma tilt_pos {c d e : ℝ} (hs : 0 < c+d)
    (hc : 0 < 1+c*e) (hd : 0 < 1-d*e) :
    0 < tilt e c + tilt (-e) d := by
  have ht : tilt e c + tilt (-e) d = (c+d)*(1+e^2)/((1+c*e)*(1-d*e)) := by
    rw [tilt,tilt,mul_neg,← sub_eq_add_neg]
    rw [div_add_div _ _ hc.ne' hd.ne']; congr 1; ring
  rw [ht]
  positivity

lemma scalar_gain {δ η : ℝ} (K : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c d e t : ℝ, |c| ≤ K → |d| ≤ K → η ≤ c+d →
      0 < t → t < ε → Real.sqrt t < ε → |Real.sqrt (e^2/t)-variance| < ε →
      0 < bumped c ε t + bumped d ε t →
      0 < 1 + bumped c ε t*e → 0 < 1 - bumped d ε t*e →
      ∀ z : ℝ, 0 < z → strength c d z * payoff c d e δ t ≤
        strength (tilt e (bumped c ε t)) (tilt (-e) (bumped d ε t)) (z*(1+t)⁻¹) := by
  obtain ⟨r,hr,hh⟩ := channel_uniform (M := K) hδ hη
  let ε := r/2
  have he : 0 < ε := half_pos hr
  have he' : ε < r := half_lt_self hr
  refine ⟨ε,he,?_⟩
  intro c d e t hc hd hs ht ht' hs' hk hp h1 h2 z hz
  obtain ⟨s,hsq,hprod⟩ := signed_speed (e := e) ht
  have hs0 : |s| < r := by rw [← Real.sqrt_sq_eq_abs,hsq]; exact hs'.trans he'
  have hu : 0 < 1+t := by positivity
  have hb : |-(1+t)⁻¹+1| < r := by
    rw [show -(1+t)⁻¹+1 = t/(1+t) by field_simp; ring,abs_of_pos (by positivity : 0 < t/(1+t))]
    exact (div_le_self ht.le (by linarith)).trans_lt (ht'.trans he')
  have hm := hh c d (drag c+ε) (drag d+ε) (-(1+t)⁻¹) (Real.sqrt (e^2/t)) s
    hc hd hs (by rwa [add_sub_cancel_left,abs_of_pos he])
    (by rwa [add_sub_cancel_left,abs_of_pos he]) hb (hk.trans he') hs0
  have h3 : 1 + -(1+t)⁻¹*s^2 = (1+t)⁻¹ := by rw [hsq]; field_simp; ring
  have h4 (x : ℝ) : slide x (drag x+ε) s = bumped x ε t := by rw [slide,hsq,bumped]
  have hg := gain_bound hz (hη.trans_le hs) (by rw [h3]; positivity)
    (by rw [h4,h4]; exact hp) (by rw [h4,hprod]; exact h1)
    (by rw [h4,hprod]; exact h2) hm
  have h5 : response c d (Real.sqrt (e^2/t)) s δ = payoff c d e δ t := by
    rw [response,ratio,payoff]
    linear_combination (c-d)/3*hprod - δ*hsq
  rw [h5,h4,h4,hprod,h3] at hg
  rwa [tilt,tilt,mul_neg,← sub_eq_add_neg,sub_neg_eq_add]

def Move (L : Lane) (s : Height) (k t pay : ℝ) :=
  ∃ B : Lane, Link L.A B.A s k t ∧
    ∀ z : ℝ, 0 < z → strength L.c L.d z * pay ≤ strength B.c B.d (z*t)

def Advance (L : Lane) (s : Height) (δ : ℝ) :=
  ∃ U V : Lane, ∃ t : ℝ, 0 < t ∧
    Link L.A U.A s variance t ∧ Link L.A V.A s (-variance) t ∧
    ∀ z : ℝ, 0 < z →
      2*(1-δ*s.d^2)*strength L.c L.d z ≤
        strength U.c U.d (z*t) + strength V.c V.d (z*t)

variable {ι : Type*} {u : Ultrafilter ι} {W : Window} {P : ι → Trial W}
namespace Flow
variable (F : Flow P u)
include F

lemma move {δ η K k : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hk : k^2 = 3/2)
    (hc : ∀ i, |(P i).L.c| ≤ K) (hd : ∀ i, |(P i).L.d| ≤ K)
    (hs : ∀ i, η ≤ (P i).L.c+(P i).L.d) :
    ∀ᶠ i in (u : Filter ι), Move (P i).L (P i).s k (P i).H.scale⁻¹
      (payoff (P i).L.c (P i).L.d ((P i).e k) δ (P i).H.tau) := by
  obtain ⟨ε,hε,hg⟩ := scalar_gain K hδ hη
  have hu := update_labels (s := fun i => (P i).s) (A := fun i => (P i).H)
    (B := fun i => (P i).L.A) (fun i => (P i).same) (fun i => (P i).L.ends)
    hc hd F.h (Eventually.of_forall fun i => (P i).s.pos) F.ht F.pos hε
  obtain ⟨c,hc'⟩ := bounded_limit (u := u) (f := fun i => (P i).L.c) (M := K)
    (Eventually.of_forall fun i => by simpa using hc i)
  obtain ⟨d,hd'⟩ := bounded_limit (u := u) (f := fun i => (P i).L.d) (M := K)
    (Eventually.of_forall fun i => by simpa using hd i)
  have hcd := hη.trans_le (ge_of_tendsto (hc'.add hd') (Eventually.of_forall hs))
  have hcc : Tendsto (fun i => bumped (P i).L.c ε (P i).H.tau) u (𝓝 c) := by
    have ht := hc'.add ((((show Continuous drag by unfold drag; fun_prop).continuousAt.tendsto.comp
      hc').add_const ε).mul F.tau)
    simpa only [Function.comp_def,mul_zero,add_zero,bumped] using ht
  have hdd : Tendsto (fun i => bumped (P i).L.d ε (P i).H.tau) u (𝓝 d) := by
    have ht := hd'.add ((((show Continuous drag by unfold drag; fun_prop).continuousAt.tendsto.comp
      hd').add_const ε).mul F.tau)
    simpa only [Function.comp_def,mul_zero,add_zero,bumped] using ht
  have h1 := ((hcc.mul (F.e_zero hk)).const_add 1).eventually
    (lt_mem_nhds (by simp : (0:ℝ) < 1+c*0))
  have h2 := ((hdd.mul (F.e_zero hk)).const_sub 1).eventually
    (lt_mem_nhds (by simp : (0:ℝ) < 1-d*0))
  have h3 := (hcc.add hdd).eventually (lt_mem_nhds hcd)
  have h4 := ((F.e_speed hk).sub_const variance).abs
  rw [sub_self,abs_zero] at h4
  have h5 := F.tau.sqrt
  rw [Real.sqrt_zero] at h5
  filter_upwards [hu,h1,h2,h3,F.tau_pos,F.driver_small hk,F.tau.eventually (gt_mem_nhds hε),
    h5.eventually (gt_mem_nhds hε),h4.eventually (gt_mem_nhds hε)]
    with i hi he1 he2 hp ht hne ht' hs' hk'
  let x := bumped (P i).L.c ε (P i).H.tau
  let y := bumped (P i).L.d ε (P i).H.tau
  have hl : label ((P i).moved k) (tilt ((P i).e k) x) (tilt (-(P i).e k) y) :=
    label_twist (cay_real _) hi he1 he2
  refine ⟨⟨_,_,_,tilt_pos hp he1 he2,(P i).return_tip hne.1 hne.2.1 hl,hl⟩,
    (P i).link k,?_⟩
  have he : (P i).H.scale = 1+(P i).H.tau := by unfold Hull.tau; ring
  rw [he]
  exact hg _ _ _ _ (hc i) (hd i) (hs i) ht ht' hs' hk' hp he1 he2

lemma advance {δ η K : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hc : ∀ i, |(P i).L.c| ≤ K) (hd : ∀ i, |(P i).L.d| ≤ K)
    (hs : ∀ i, η ≤ (P i).L.c+(P i).L.d) :
    ∀ᶠ i in (u : Filter ι), Advance (P i).L (P i).s δ := by
  let b := δ/(2*F.q)
  have hq := F.pos
  have hb : 0 < b := by unfold b; positivity
  have he : F.q * (0/3 - 2*b) = -δ := by unfold b; field_simp; ring
  obtain ⟨c,hc'⟩ := bounded_limit (u := u) (f := fun i => (P i).L.c) (M := K)
    (Eventually.of_forall fun i => by simpa using hc i)
  obtain ⟨d,hd'⟩ := bounded_limit (u := u) (f := fun i => (P i).L.d) (M := K)
    (Eventually.of_forall fun i => by simpa using hd i)
  have ht := F.ht.mul (((((hc'.sub hd').mul F.e_mean).div_const 3)).sub_const (2*b))
  rw [mul_zero,he] at ht
  filter_upwards [ht.eventually (lt_mem_nhds (by linarith : -2*δ < -δ)),
    F.move hb hη variance_sq hc hd hs,F.move (k := -variance) hb hη
      (by rw [neg_sq,variance_sq]) hc hd hs,F.tau_pos] with i hi h1 h2 h3
  obtain ⟨U,hu,hu'⟩ := h1
  obtain ⟨V,hv,hv'⟩ := h2
  refine ⟨U,V,_,inv_pos.mpr (P i).H.scale_pos,hu,hv,?_⟩
  intro z hz
  apply le_trans _ (add_le_add (hu' z hz) (hv' z hz))
  rw [← mul_add,mul_comm (2*(1-δ*(P i).s.d^2))]
  apply mul_le_mul_of_nonneg_left _ (strength_nonneg (P i).L.pos.le)
  change -2*δ < (P i).H.tau/(P i).s.d^2 * _ at hi
  rw [div_mul_eq_mul_div,lt_div_iff₀ (sq_pos_of_pos (P i).s.pos),
    mul_sub,← mul_div_assoc,mul_left_comm _ _ (_/_),mul_div_cancel₀ _ h3.ne'] at hi
  unfold payoff
  linarith only [hi]

end Flow

lemma trial_uniform {δ η K : ℝ} (hδ : 0 < δ) (hη : 0 < η) (W : Window) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ P : Trial W, P.s.d = h → |P.L.c| ≤ K → |P.L.d| ≤ K →
      η ≤ P.L.c+P.L.d → Advance P.L P.s δ := by
  apply transfer_ultra
  intro u hu
  by_contra hn
  have hf := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  push Not at hf
  let viol := fun t (Q : Trial W) => Q.s.d = t ∧ |Q.L.c| ≤ K ∧ |Q.L.d| ≤ K ∧
    η ≤ Q.L.c+Q.L.d ∧ ¬Advance Q.L Q.s δ
  change ∀ᶠ t in (u : Filter ℝ), ∃ Q, viol t Q at hf
  obtain ⟨v,Q,hQ⟩ := hf.exists
  classical
  let P : ℝ → Trial W := fun t => if ht : ∃ p, viol t p then ht.choose else Q
  have he : ∀ᶠ t in (u : Filter ℝ), viol t (P t) := by
    filter_upwards [hf] with t ht
    simp only [P,dite_eq_left ht]
    exact ht.choose_spec
  have hb (t : ℝ) : |(P t).L.c| ≤ K ∧ |(P t).L.d| ≤ K ∧ η ≤ (P t).L.c+(P t).L.d := by
    by_cases ht : ∃ p, viol t p
    · simp only [P,dite_eq_left ht]
      exact ⟨ht.choose_spec.2.1,ht.choose_spec.2.2.1,ht.choose_spec.2.2.2.1⟩
    simp only [P,dite_eq_right ht]
    exact ⟨hQ.2.1,hQ.2.2.1,hQ.2.2.2.1⟩
  have hd : Tendsto (fun t => (P t).s.d) u (𝓝 0) := by
    apply (tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)).congr'
    filter_upwards [he] with t ht using ht.1.symm
  obtain ⟨F⟩ := flow_exists hd
  obtain ⟨i,hi,hi'⟩ := (he.and (F.advance hδ hη (fun t => (hb t).1)
    (fun t => (hb t).2.1) (fun t => (hb t).2.2))).exists
  exact hi.2.2.2.2 hi'

theorem step_uniform {δ η K a : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hK : 0 < K) (ha : 0 < a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s : Height, s.d = h → ∀ L : Lane, L.A.Omits a →
      ‖L.A.out 0‖ ≤ 1/2 → |L.c| ≤ K → |L.d| ≤ K → η ≤ L.c+L.d → Advance L s δ := by
  obtain ⟨R,hR,hR'⟩ := exists_between (show (0:ℝ) < min 1 (2/(1+K)/8) by positivity)
  rw [lt_min_iff] at hR'
  obtain ⟨W,rfl,rfl⟩ := window_exists hR hR'.1 ha
  filter_upwards [trial_uniform (K := K) hδ hη W,W.small.filter_mono nhdsWithin_le_nhds]
    with h ht hsm
  rintro s rfl L hn hp hc hd hs
  have hf := label_free L.ends ((le_abs_self _).trans hc) ((le_abs_self _).trans hd)
    (by linarith [hR'.2] : 8*W.R ≤ 2/(1+K))
  have hm : W.Mark L.A := ⟨hn,hf,L.tip,hp⟩
  obtain ⟨H,hH⟩ := hm.hull s hsm
  exact ht ⟨L,s,hm,hsm,H,hH⟩ rfl hc hd hs

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
