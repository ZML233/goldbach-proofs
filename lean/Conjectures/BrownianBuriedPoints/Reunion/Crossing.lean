import Conjectures.BrownianBuriedPoints.Reunion.MeanGain
import Conjectures.BrownianBuriedPoints.Reunion.Iteration

section

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

structure Clear (A : Atlas) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1/64
  cap : ball (1:ℂ) (4*r) ∩ disk ⊆ A.U
  pole : ‖A.out 0‖ ≤ 1/2

namespace Clear
variable {A : Atlas} {r : ℝ} (h : Clear A r)
include h

lemma half : ball (1:ℂ) (2*r) ∩ disk ⊆ A.U :=
  (inter_subset_inter_left _ (ball_subset_ball (by linarith [h.pos] : 2*r ≤ 4*r))).trans h.cap

lemma holo : DifferentiableOn ℂ A.chart (ball 0 r) :=
  (A.chart_bound h.pos h.small h.half h.pole).1

lemma up {x : ℂ} (hx : x ∈ ball (0:ℂ) r) (hu : 0 < x.im) :
    A.chart x ∈ disk ∧ A.out (A.chart x) = cay x := by
  have hx' : ‖x‖ < r := by simpa using hx
  rw [A.chart_in h.pos h.half hu hx']
  have hc := upper_cap h.pos h.half hu hx'
  exact ⟨A.inTo hc,A.right _ hc⟩

lemma flat {x : ℂ} (hx : x ∈ ball (0:ℂ) r) (hu : x.im = 0) :
    A.chart x ∈ circ := by
  have hh : cay x ∈ circ := by
    have he : (x.re:ℂ) = x := by apply Complex.ext <;> simp [hu]
    exact he ▸ cay_real x.re
  have h' : ‖x‖ < r := by simpa using hx
  have hv := cay_dist (v := x) hu.ge
  have hc : ball (cay x) (2*r) ∩ disk ⊆ A.U := by
    rintro z ⟨hz,hz'⟩
    exact h.cap ⟨mem_ball.mpr (by linarith [mem_ball.mp hz,dist_triangle z (cay x) 1]),hz'⟩
  exact on_circ.mpr (A.cap_norm hh h.pos hc)

lemma down {x : ℂ} (hx : x ∈ ball (0:ℂ) r) (hu : x.im < 0) :
    1 < ‖A.chart x‖ ∧ rev (A.chart x) = A.chart (conj x) := by
  have hx' : ‖x‖ < r := by simpa using hx
  obtain ⟨h1,h2,he⟩ := A.chart_out h.pos (by linarith [h.small]) h.half hu hx'
  have hp : 0 < (conj x).im := by simpa
  have hv : ‖conj x‖ < r := by rwa [norm_conj]
  have ht := A.tiny h.pos h.small h.half h.pole hp hv
  rw [A.chart_in h.pos h.half hp hv,Atlas.chart,A.refl_out h2 h1,he,norm_rev,rev_rev]
  exact ⟨(one_lt_inv₀ (by linarith : 0 < ‖A.inn (cay (conj x))‖)).mpr
    (in_disk.mp (A.inTo (upper_cap h.pos h.half hp hv))),rfl⟩

lemma sign {x : ℂ} (hx : x ∈ ball (0:ℂ) r) :
    (A.chart x ∈ disk ↔ 0 < x.im) ∧ (A.chart x ∈ circ ↔ x.im = 0) := by
  rcases lt_trichotomy x.im 0 with hh|hh|hh
  · rw [in_disk,on_circ]
    have hd := (h.down hx hh).1
    exact ⟨iff_of_false hd.not_gt hh.not_gt,iff_of_false hd.ne' hh.ne⟩
  · rw [in_disk,on_circ,on_circ.mp (h.flat hx hh),hh]; simp
  rw [on_circ]
  exact ⟨iff_of_true (h.up hx hh).1 hh,iff_of_false (in_disk.mp (h.up hx hh).1).ne hh.ne'⟩

lemma up_inj {x y : ℂ} (hx : x ∈ ball (0:ℂ) r) (hy : y ∈ ball (0:ℂ) r)
    (hp : 0 < x.im) (he : A.chart x = A.chart y) : x = y := by
  have hq := (h.sign hy).1.mp (he ▸ (h.up hx hp).1)
  exact cay_bij.injOn hp hq ((h.up hx hp).2.symm.trans
    ((congrArg A.out he).trans (h.up hy hq).2))

lemma opened {x : ℂ} (hx : x ∈ ball (0:ℂ) r) (hp : x.im = 0) :
    𝓝 (A.chart x) ≤ map A.chart (𝓝 x) := by
  apply ((h.holo.analyticAt (isOpen_ball.mem_nhds hx)).eventually_constant_or_nhds_le_map_nhds).resolve_left
  intro he
  have hcl : x ∈ closure upper := by
    have hh : x ∈ closure {w : ℂ | 0 < w.im} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨x+(ε/2:ℝ)*I,?_,?_⟩
      · simp [hp,hε]
      rw [dist_comm,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,norm_I,
        norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
      linarith
    exact hh
  obtain ⟨y,⟨hy,hy'⟩,h₁⟩ := mem_closure_iff_nhds.mp hcl _
    (inter_mem (isOpen_ball.mem_nhds hx) he)
  exact (in_disk.mp (h.up hy h₁).1).ne ((congrArg norm (show A.chart y = A.chart x from hy')).trans
    (on_circ.mp (h.flat hx hp)))

lemma inj : InjOn A.chart (ball (0:ℂ) r) := by
  intro x hx y hy he
  rcases lt_trichotomy 0 x.im with hp|hp|hp
  · exact h.up_inj hx hy hp he
  · have hq := (h.sign hy).2.mp (he ▸ h.flat hx hp.symm)
    by_contra hne
    obtain ⟨s,t,hs,ht,hx',hy',hst⟩ := t2_separation hne
    have h3 : A.chart '' (s ∩ ball 0 r) ∈ 𝓝 (A.chart x) :=
      h.opened hx hp.symm (image_mem_map (inter_mem (hs.mem_nhds hx') (isOpen_ball.mem_nhds hx)))
    have h4 : A.chart '' (t ∩ ball 0 r) ∈ 𝓝 (A.chart y) :=
      h.opened hy hq (image_mem_map (inter_mem (ht.mem_nhds hy') (isOpen_ball.mem_nhds hy)))
    rw [he] at h3
    obtain ⟨z,⟨⟨v,hv,rfl⟩,⟨u,hu,he'⟩⟩,hz⟩ := mem_closure_iff_nhds.mp
      (circ_closure (h.flat hy hq)) _ (inter_mem h3 h4)
    have huv := h.up_inj hv.2 hu.2 ((h.sign hv.2).1.mp hz) he'.symm
    exact disjoint_left.mp hst hv.1 (huv.symm ▸ hu.1)
  have hq : y.im < 0 := by
    rcases lt_trichotomy y.im 0 with hq|hq|hq
    · exact hq
    · exact False.elim (hp.ne ((h.sign hx).2.mp (he.symm ▸ h.flat hy hq)))
    · exact False.elim (hp.not_gt ((h.sign hx).1.mp (he.symm ▸ (h.up hy hq).1)))
  have hv := h.up_inj (x := conj x) (y := conj y) (by simpa using hx) (by simpa using hy)
    (by simpa) (by rw [← (h.down hx hp).2,← (h.down hy hq).2,he])
  exact (starRingEnd ℂ).injective hv


lemma width :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
      (∀ z ∈ disk, dist z (A.reflected 1) < w → dist (A.out z) 1 < 2*r) ∧
      (∀ z ∈ disk, dist z 1 ≤ r/2 → dist (A.inn z) (A.reflected 1) ≤ 8*w) := by
  have hr := h.pos
  let f := fun v : ℂ => A.chart ((r:ℂ)*v)
  have hv : MapsTo (fun v : ℂ => (r:ℂ)*v) disk (ball (0:ℂ) r) := by
    intro v hv
    rw [mem_ball,dist_zero_right,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (in_disk.mp hv)
  have hd : DifferentiableOn ℂ f disk := h.holo.comp (differentiableOn_id.const_mul _) hv
  have hi : InjOn f disk := fun _ hx _ hy he =>
    mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') (h.inj (hv hx) (hv hy) he)
  have hp := norm_pos_iff.mpr (holo_deriv_ne_zero_of_injOn open_disk hd hi zero_disk)
  let w := ‖deriv f 0‖/4
  have hw : 0 < w := by unfold w; positivity
  have hf : f 0 = A.reflected 1 := by simp [f,Atlas.chart,cay_zero]
  have hq : ball (A.reflected 1) w ⊆ f '' disk := by
    have h' := koebe_quarter_ball_subset hd hi zero_disk
    simpa only [w,disk,hf,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one,
      one_div,div_eq_inv_mul] using h'
  have hs (z : ℂ) (hz : z ∈ disk) (hz' : dist z (A.reflected 1) < w) :
      dist (A.out z) 1 < 2*r := by
    obtain ⟨v,hv',rfl⟩ := hq (mem_ball.mpr hz')
    have hu := (h.sign (hv hv')).1.mp hz
    change dist (A.out (A.chart _)) 1 < _
    rw [(h.up (hv hv') hu).2]
    exact (cay_dist hu.le).trans_lt (by
      have hh := mem_ball.mp (hv hv')
      rw [dist_zero_right] at hh
      linarith)
  refine ⟨w,hw,?_,hs,?_⟩
  · by_contra! h'
    have h1 := hs 0 zero_disk (by rw [dist_zero_left,A.cap_norm one_circ hr h.half];exact h')
    have h2 := dist_triangle (1:ℂ) (A.out 0) 0
    rw [dist_zero_right,norm_one,dist_comm,dist_zero_right] at h2
    linarith [h.small,h.pole]
  intro z hz hz'
  have h1 := port_dist (z := z) (by linarith [h.small])
  let v := port z/(r:ℂ)
  have h2 : ‖v‖ ≤ 1/2 := by
    rw [show v = _ from rfl,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr]
    linarith
  have h3 := koebe_growth_bound hd hi (in_disk.mpr (show ‖v‖ < 1 by linarith))
  have h4 : f v = A.inn z := by
    unfold f v
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hr.ne'),
      A.chart_in hr h.half (port_maps hz) (by linarith),cay_port (port_ne hz)]
  rw [h4,hf] at h3
  rw [dist_eq_norm_sub]
  have h5 : ‖v‖ / (1-‖v‖)^2 ≤ 2 := by
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < 1-‖v‖) 2)]
    nlinarith
  exact h3.trans ((mul_le_mul_of_nonneg_right h5 hp.le).trans (by unfold w;linarith))

lemma freedom {w : ℝ}
    (hs : ∀ z ∈ disk, dist z (A.reflected 1) < w → dist (A.out z) 1 < 2*r)
    {z : ℂ} (hz : z ∈ circ) (hz' : dist z (A.reflected 1) < w) : Free A.out z := by
  by_contra hn
  obtain ⟨u,hu,y,hy,hv⟩ := bad_limit hn
  have ht : Tendsto (fun x : ℂ => x) u (𝓝 z) :=
    tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  have hd : ∀ᶠ x in (u : Filter ℂ), x ∈ disk := hu self_mem_nhdsWithin
  have hh : dist y 1 ≤ 2*r := by
    apply le_of_tendsto (hv.dist tendsto_const_nhds)
    filter_upwards [hd,(ht.dist tendsto_const_nhds).eventually (gt_mem_nhds hz')]
      with x hx hx' using (hs x hx hx').le
  have ha : y ∈ A.U := h.cap ⟨mem_ball.mpr (by linarith [h.pos]),hy⟩
  have hb : Tendsto (fun x : ℂ => x) u (𝓝 (A.inn y)) := by
    apply ((A.in_diff ha).continuousAt.tendsto.comp hv).congr'
    filter_upwards [hd] with x hx using A.left x hx
  have he := tendsto_nhds_unique ht hb
  exact (in_disk.mp (A.inTo ha)).ne (by rw [← he,on_circ.mp hz])

lemma labels {w : ℝ} (hw : 0 < w)
    (hs : ∀ z ∈ disk, dist z (A.reflected 1) < w → dist (A.out z) 1 < 2*r) :
    label (A.twist one_circ (on_circ.mpr (A.cap_norm one_circ h.pos h.half))) (2/w) (2/w) := by
  let y := A.reflected 1
  have hy : y ∈ circ := on_circ.mpr (A.cap_norm one_circ h.pos h.half)
  intro z hz hn
  have h1 : w ≤ dist z 1 := by
    by_contra! h'
    have hu : y*z ∈ circ := by rw [on_circ,norm_mul,on_circ.mp hy,on_circ.mp hz,one_mul]
    have hv : dist (y*z) y < w := by
      rw [dist_eq_norm_sub,← mul_sub_one,norm_mul,on_circ.mp hy,one_mul,← dist_eq_norm_sub]
      exact h'
    have hf := h.freedom hs hu hv
    have ht : Tendsto (fun a => y*a) (𝓝[disk] z) (𝓝[disk] (y*z)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuousAt_const.mul continuousAt_id).continuousWithinAt.tendsto,
          Eventually.mono self_mem_nhdsWithin fun _ ha => (circ_disk hy).mpr ha⟩
    apply hn
    apply (hf.comp ht).congr'
    filter_upwards with a
    change ‖A.out (y*a)‖ = ‖conj (1:ℂ)*A.out (y*a)‖
    simp
  have h2 := point_coord hz (dist_pos.mp (hw.trans_le h1))
  refine ⟨coord z,?_,h2.symm⟩
  have hp : 0 < ‖I+(coord z:ℂ)‖ := norm_pos_iff.mpr (cay_ne (by simp))
  have h3 : w ≤ 2/‖I+(coord z:ℂ)‖ := by rw [← point_dist,h2];exact h1
  have h4 : |coord z| ≤ ‖I+(coord z:ℂ)‖ := by
    simpa using abs_re_le_norm (I+(coord z:ℂ))
  exact abs_le.mp (h4.trans ((le_div_iff₀ hw).mpr
    (by linarith [(le_div_iff₀ hp).mp h3])))

end Clear

lemma low_gain {w : ℝ} (hw : 0 < w) (h1 : w ≤ 1) :
    w ≤ 8*strength (2/w) (2/w) 4 := by
  have h2 : 0 < 2/w+2/w := by positivity
  have h3 : w^3 ≤ (8*strength (2/w) (2/w) 4)^3 := by
    rw [mul_pow,strength_cube h2.le]
    unfold charge
    field_simp
    nlinarith [show (w^2 + 4)^2 ≤ 25 by nlinarith [show w^2 ≤ 1 by nlinarith]]
  exact le_of_not_gt (fun h => h3.not_gt
    (pow_lt_pow_left₀ h (mul_nonneg (by norm_num) (strength_nonneg h2.le)) (by decide)))

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ComplexConjugate ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux LandingHarmonicLaw LandingRiemannMap
noncomputable section

abbrev Z := LandingAux.Y

def gate (c : ℂ) (r : ℝ) := {z : ℂ | dist (z/c) 1 < r/2}

def thru (H : Set ℂ) (c : ℂ) (r : ℝ) (y : ℂ) :=
  {f : Ω | Z y f 0 = y ∧ ∃ t : ℝ, 0 < t ∧ ‖Z y f t/c‖ = 1 ∧ Z y f t ∈ gate c r ∧
    ∀ s ∈ Ico 0 t, Z y f s/c ∈ disk \ H}

lemma thru_chart {H : Set ℂ} (hc : IsClosed H) (hh : IsConnected H) (hs : (diskᶜ ∩ H).Nonempty)
    {c y : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1/64) (hy : ‖y/c‖ ≤ 1/2)
    (hfree : ∀ z ∈ ball (1:ℂ) (4*r), z ∉ H)
    (hne : (thru H c r y).Nonempty) :
    ∃ A : Atlas, A.out 0 = y/c ∧ A.U ⊆ disk \ H ∧ Clear A r ∧
      thru H c r y ⊆ A.escape c y (gate c r) := by
  let S := diskᶜ ∪ H
  let U := connectedComponentIn Sᶜ (y/c)
  have hs' : Sᶜ = disk \ H := by simp [S,sdiff_eq]
  have hc' : IsClosed S := open_disk.isClosed_compl.union hc
  have hh' : IsConnected S :=
    IsConnected.union hs (isConnected_compl_ball 0 zero_lt_one) hh
  have sub : U ⊆ disk \ H := hs' ▸ connectedComponentIn_subset Sᶜ (y/c)
  have ss {f : Ω} {t : ℝ} (ht : 0 < t) (h0 : Z y f 0 = y)
      (h : ∀ s ∈ Ico 0 t, Z y f s/c ∈ disk \ H) :
      ∀ s ∈ Ico 0 t, Z y f s/c ∈ U := by
    let w := fun s => Z y f s/c
    have hw : Continuous w := (continuous_Y y f).div_const c
    have hu : w '' Ico 0 t ⊆ Sᶜ := by
      rw [hs']
      rintro _ ⟨s,hs,rfl⟩
      exact h s hs
    have h1 : y/c ∈ w '' Ico 0 t := ⟨0,⟨le_rfl,ht⟩,by simp [w,h0]⟩
    exact fun _ hs => (isPreconnected_Ico.image w hw.continuousOn).subset_connectedComponentIn
      h1 hu (mem_image_of_mem _ hs)
  obtain ⟨f,h0,t,ht,_,hg,hstay⟩ := hne
  have hstart : y/c ∈ U := by simpa only [h0] using ss ht h0 hstay 0 ⟨le_rfl,ht⟩
  have hU : IsOpen U := hc'.isOpen_compl.connectedComponentIn
  have hp : y/c ∉ S := connectedComponentIn_subset Sᶜ _ hstart
  obtain ⟨A,ha,ha'⟩ := atlas_exists hU (isConnected_connectedComponentIn_iff.mpr hp).isPreconnected
    (sub.trans sdiff_subset) (isConnected_compl_connectedComponentIn hc' hh' hp).isPreconnected hstart
  refine ⟨A,ha',ha.symm ▸ sub,⟨hr,hr',?_,by rwa [ha']⟩,?_⟩
  · change dist (Z y f t/c) 1 < r/2 at hg
    have he : t ∈ closure (Ico 0 t) := by rw [closure_Ico ht.ne];exact right_mem_Icc.mpr ht.le
    have hc1 : Continuous (fun s => Z y f s/c) := (continuous_Y y f).div_const c
    obtain ⟨s,hs,hst⟩ := mem_closure_iff_nhds.mp he _
      (hc1.continuousAt (x := t) (ball_mem_nhds _ (show 0 < 4*r - dist (Z y f t/c) 1 by linarith)))
    have h1 := ss ht h0 hstay s hst
    have h2 : Z y f s/c ∈ ball (1:ℂ) (4*r) ∩ disk := by
      have hd : dist (Z y f s/c) (Z y f t/c) < 4*r - dist (Z y f t/c) 1 := mem_ball.mp hs
      exact ⟨mem_ball.mpr (by linarith [dist_triangle (Z y f s/c) (Z y f t/c) 1]),(sub h1).1⟩
    have hm : ball (1:ℂ) (4*r) ∩ disk ⊆ Sᶜ := by
      rw [hs']
      exact fun _ hz => ⟨hz.2,hfree _ hz.1⟩
    rw [ha,show U = connectedComponentIn Sᶜ (Z y f s/c) from connectedComponentIn_eq h1]
    exact ((convex_ball (1:ℂ) (4*r)).inter (convex_ball 0 1)).isPreconnected.subset_connectedComponentIn h2 hm
  rintro g ⟨h₀,t',ht',he,hg',hstay'⟩
  refine ⟨t',ht',hg',fun h => (in_disk.mp (A.sub h)).ne he,?_⟩
  rw [ha]
  exact ss ht' h₀ hstay'

variable {P : Measure F} [IsProbabilityMeasure P]

lemma thru_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {H : Set ℂ} (hc : IsClosed H) (hh : IsConnected H) (hs : (diskᶜ ∩ H).Nonempty)
    {c o y : ℂ} (hc' : c ≠ 0) {r b R : ℝ} (hr : 0 < r) (hr' : r < 1/64)
    (hb : 0 < b) (hb' : ball (0:ℂ) b ⊆ H) (hy : ‖y/c‖ ≤ R) (hR : R ≤ 1/2)
    (hfree : ∀ z ∈ ball (1:ℂ) (4*r), z ∉ H)
    {f : Trio} (hf : travels (disk ∩ H) c o f)
    {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ L : Lane, L.A.Omits b → ‖L.A.out 0‖ ≤ R →
      travels (disk \ L.A.U) c o f → strength L.c L.d 4 ≤ G) :
    (P.prod P).real (thru H c r y) ≤ 1024*G := by
  by_cases hem : (thru H c r y).Nonempty
  · obtain ⟨A,ha,hsu,hc₁,he⟩ := thru_chart hc hh hs hr hr' (hy.trans hR) hfree hem
    obtain ⟨w,hw,hw1,h₁,h₂⟩ := hc₁.width
    let hq := on_circ.mpr (A.cap_norm one_circ hr hc₁.half)
    let B := A.twist one_circ hq
    have hu : B.U = A.U := by ext z;change (1:ℂ)*z ∈ A.U ↔ _;rw [one_mul]
    have h0 : B.out 0 = y/c := by simp [B,Atlas.twist,ha]
    have hn : B.Omits b := by
      intro z hz
      by_contra! h
      exact (hsu (hu ▸ B.outTo hz)).2 (hb' (by simpa using h))
    have hl := hc₁.labels hw h₁
    have ht := point_tip one_circ hr hc₁.half
    let L : Lane := ⟨B,2/w,2/w,by positivity,
      full_tip one_circ hq (tip_of_label hb hn hl) ht.1 ht.2,hl⟩
    have hg' := hg L hn (by change ‖B.out 0‖ ≤ R; rwa [h0])
      (travels_mono hf (fun _ hz => ⟨hz.1,fun h => (hsu (hu ▸ h)).2 hz.2⟩))
    have h3 : w ≤ 8*G := (low_gain hw hw1).trans (mul_le_mul_of_nonneg_left hg' (by norm_num))
    obtain ⟨u,harm,hnn,hbar,hbnd⟩ := barrier_one hq (show 0 < 16*w by positivity)
    have ho : IsOpen (gate c r) :=
      isOpen_lt ((continuous_id.div_const c).dist continuous_const) continuous_const
    have hcl : closure (gate c r) ⊆ {z : ℂ | dist (z/c) 1 ≤ r/2} :=
      closure_minimal (fun z h => (show dist (z/c) 1 < r/2 from h).le)
        (isClosed_le ((continuous_id.div_const c).dist continuous_const) continuous_const)
    have hub : ∀ z ∈ disk, c*A.out z ∈ closure (gate c r) → 1 ≤ u z := by
      intro z hz hh'
      have h : dist (c*A.out z/c) 1 ≤ r/2 := hcl hh'
      rw [mul_div_cancel_left₀ _ hc'] at h
      have h4 := h₂ _ (A.sub (A.outTo hz)) h
      rw [A.left _ hz] at h4
      exact hbar z hz (mem_ball.mpr (by linarith))
    have h₀ : y/c ∈ A.U := ha ▸ A.outTo zero_disk
    have hu' := Atlas.escape_bound hB hc' h₀ ho harm hnn hub
    rw [← ha,A.left _ zero_disk] at hu'
    exact (measureReal_mono he).trans (hu'.trans
      ((hbnd _ (by simp : ‖(0:ℂ)‖ ≤ 1/2)).trans (by linarith)))
  rw [not_nonempty_iff_eq_empty.mp hem,measureReal_empty]
  positivity

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux LandingHarmonicLaw AvoidanceAnnulusExit
noncomputable section

def race (K : Set ℂ) (R : ℝ) (y : ℂ) : Set Ω :=
  {f | Z y f 0 = y ∧ ∃ t : ℝ, 0 ≤ t ∧ R < ‖Z y f t‖ ∧ ∀ s ∈ Icc 0 t, Z y f s ∉ K}

lemma race_meas {K : Set ℂ} (hK : IsClosed K) (R : ℝ) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ race K R p.1} := by
  have h (t : ℝ) : Continuous (fun p : ℂ × Ω => Z p.1 p.2 t) := by
    unfold Z LandingAux.Y X; fun_prop
  have ho : IsOpen {p : ℂ × Ω | ∃ t : ℝ, 0 ≤ t ∧ R < ‖Z p.1 p.2 t‖ ∧
      ∀ s ∈ Icc 0 t, Z p.1 p.2 s ∉ K} := by
    simp_rw [Set.ofPred_exists,Set.ofPred_and]
    apply isOpen_iUnion
    intro t
    have hc : IsClosed {p : ℂ × Ω | ∃ s ∈ Icc 0 t, Z p.1 p.2 s ∈ K} := by
      let J := Icc 0 t
      have he : {p : ℂ × Ω | ∃ s ∈ Icc 0 t, Z p.1 p.2 s ∈ K} =
          Prod.fst '' {p : (ℂ × Ω) × J | Z p.1.1 p.1.2 p.2 ∈ K} := by
        ext p
        exact ⟨fun ⟨s,hs,h'⟩ => ⟨(p,⟨s,hs⟩),h',rfl⟩,by rintro ⟨⟨q,s⟩,h',rfl⟩;exact ⟨s,s.2,h'⟩⟩
      rw [he]
      exact isClosedMap_fst_of_compactSpace _ (hK.preimage
        (show Continuous (fun p : (ℂ × Ω) × J => Z p.1.1 p.1.2 p.2) by
          unfold Z LandingAux.Y X; fun_prop))
    have h₁ : IsOpen {_p : ℂ × Ω | 0 ≤ t} := by by_cases ht : 0 ≤ t <;> simp [ht]
    refine h₁.inter ((isOpen_lt continuous_const (h t).norm).inter ?_)
    simpa only [compl_ofPred,not_exists,not_and] using hc.isOpen_compl
  exact (isClosed_eq (h 0) continuous_fst).measurableSet.inter ho.measurableSet

lemma Z_shift (y : ℂ) (f : Ω) (u : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    Z (Z y f u) (shiftMap2 u f) s = Z y f (u+s) := by
  unfold Z LandingAux.Y
  rw [X_shiftMap2 u f hs]; ring

lemma race_tail {K : Set ℂ} {y : ℂ} {R t : ℝ} {f : Ω} (hh : R < ‖Z y f t‖)
    (hs : ∀ s ∈ Icc 0 t, Z y f s ∉ K) {u : ℝ≥0} (hu : (u:ℝ) ≤ t) :
    shiftMap2 u f ∈ race K R (Z y f u) := by
  refine ⟨by rw [Z_shift _ _ _ le_rfl,add_zero],t-u,sub_nonneg.mpr hu,?_,?_⟩
  · rw [Z_shift _ _ _ (sub_nonneg.mpr hu),add_sub_cancel];exact hh
  intro s h
  rw [Z_shift _ _ _ h.1]
  exact hs _ ⟨add_nonneg u.coe_nonneg h.1,by linarith [h.2]⟩

variable {P : Measure F} [IsProbabilityMeasure P]

lemma race_step (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {K S O : Set ℂ} (hK : IsClosed K) (hS : IsClosed S) (ho : IsOpen O)
    {B R : ℝ} (hb : 0 ≤ B) (hb' : ∀ w ∈ O, (P.prod P).real (race K R w) ≤ B)
    {y : ℂ} {E : Set Ω}
    (h : ∀ f ∈ E, ∃ t : ℝ, 0 ≤ t ∧ R < ‖Z y f t‖ ∧ (∀ s ∈ Icc 0 t, Z y f s ∉ K) ∧
      ∃ u ∈ Icc 0 t, Z y f u ∈ O ∧ ∀ s ∈ Icc 0 u, Z y f s ∉ S) :
    (P.prod P).real E ≤
      (P.prod P).real {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ Z y f t ∈ O ∧
        ∀ s ∈ Icc 0 t, Z y f s ∉ S} * B := by
  apply strongMarkov_first_hit_open hB ho hS (After := race K R)
    ((ho.measurableSet.preimage measurable_fst).inter (race_meas hK R)) hb hb'
  intro f hf
  obtain ⟨t,_,ht,hs,u,hu,hu',hs'⟩ := h f hf
  exact ⟨u,hu.1,hu',hs',fun _ hw _ _ => race_tail ht hs (hw.trans hu.2)⟩

def band (a : ℝ) := {z : ℂ | 3*a < ‖z‖ ∧ ‖z‖ < 4*a}

lemma band_open (a : ℝ) : IsOpen (band a) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma race_band (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {K : Set ℂ} (hK : IsClosed K) {a R M : ℝ} (ha : 0 < a) (hr : 4*a < R)
    (hm : 0 ≤ M) (hu : ∀ w ∈ band a, (P.prod P).real (race K R w) ≤ M)
    {y : ℂ} (hy : ‖y‖ ≤ 2*a) : (P.prod P).real (race K R y) ≤ M := by
  refine le_trans (race_step (y := y) hB hK hK (band_open a) hm hu ?_) (mul_le_of_le_one_left hm measureReal_le_one)
  rintro f ⟨h0,t,ht,h,h'⟩
  have hg := (continuous_Y y f).norm.continuousOn (s := Icc 0 t)
  obtain ⟨u,h₁,h₂⟩ := intermediate_value_Icc ht hg
    (show 7*a/2 ∈ Icc ‖Z y f 0‖ ‖Z y f t‖ by rw [h0];constructor <;> linarith)
  change ‖Z y f u‖ = _ at h₂
  exact ⟨t,ht,h,h',u,h₁,⟨by linarith,by linarith⟩,fun _ hs => h' _ ⟨hs.1,hs.2.trans h₁.2⟩⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux LandingHarmonicLaw
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

def NearLaw (μ : Measure Ω) (q : ℝ) :=
  ∀ (M : ℕ) {J : Set ℂ}, IsClosed J → IsConnected J → (0:ℂ) ∈ J →
    ∀ {p : ℂ} {d R : ℝ}, 0 < d → p ∈ J → 15*(64^M*d) ≤ ‖p‖ →
      ‖p‖+64^M*d ≤ R → ∀ z ∈ ball p d, μ.real (race J R z) ≤ q^M

lemma near_exists (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ NearLaw (P.prod P) q := by
  obtain ⟨p₀,hp₀,hp₁,h⟩ := beurling_continuum_scale_decay hB
  refine ⟨1-p₀,by linarith,by linarith,?_⟩
  intro M J hj hj' hj0 p d R hd hp h₀ h₁
  have h₂ {y : ℂ} (hy : dist y p < 64^M*d) : ‖y‖ < R := by
    have h₃ := dist_triangle y p 0
    rw [dist_zero_right,dist_zero_right] at h₃
    linarith
  refine h M J hj' p 0 d hd hp hj0 (by rwa [dist_zero_left]) (race J R)
    ((isOpen_ball.measurableSet.preimage measurable_fst).inter (race_meas hj R)) ?_ ?_
  · rintro z _ f ⟨t,ht,htJ,hstay⟩ ⟨_,u,hu,hr,havoid⟩
    rcases le_total u t with h'|h'
    · exact hr.not_gt (h₂ (hstay u ⟨hu,h'⟩))
    exact havoid t ⟨ht,h'⟩ htJ
  rintro z _ u f hstay ⟨_,t,ht,hr,havoid⟩
  exact race_tail hr havoid (le_of_not_gt fun h' => hr.not_gt (h₂ (hstay t ⟨ht,h'.le⟩)))

def around (J : Set ℂ) (u v d : ℝ) :=
  {z : ℂ | u < ‖z‖ ∧ ‖z‖ < v ∧ ∃ p ∈ J, dist z p < d}

lemma around_open (J : Set ℂ) (u v d : ℝ) : IsOpen (around J u v d) := by
  have he : around J u v d = {z : ℂ | u < ‖z‖} ∩
      ({z : ℂ | ‖z‖ < v} ∩ ⋃ p ∈ J, ball p d) := by
    ext; simp [around]
  rw [he]
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_iUnion (fun _ => isOpen_iUnion fun _ => isOpen_ball)))

def hitNear (J : Set ℂ) (u L d : ℝ) (y : ℂ) :=
  {f : Ω | ∃ t : ℝ, 0 ≤ t ∧ u+L < ‖Z y f t‖ ∧ (∀ s ∈ Icc 0 t, Z y f s ∉ J) ∧
    ∃ v ∈ Icc 0 t, Z y f v ∈ around J u (u+3*L/4) d}

lemma near_step (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {q : ℝ} (hq : 0 < q) (hm : NearLaw (P.prod P) q)
    {J : Set ℂ} (hj : IsClosed J) (hj' : IsConnected J) (hj0 : (0:ℂ) ∈ J)
    {u L d : ℝ} {M : ℕ} (_hl : 0 < L) (hu : L ≤ u) (hd : 0 < d)
    (hm' : 64^M*d ≤ L/32) (y : ℂ) :
    (P.prod P).real (hitNear J u L d y) ≤ (P.prod P).real (race J u y)*q^M := by
  have h₀ : d ≤ L/32 := (le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64))).trans hm'
  have hb : ∀ w ∈ around J u (u+3*L/4) d, (P.prod P).real (race J (u+L) w) ≤ q^M := by
    rintro w ⟨hw,hw',p,hp,hp'⟩
    have h1 := dist_triangle w p 0
    have h2 := dist_triangle p w 0
    rw [dist_zero_right,dist_zero_right] at h1 h2
    rw [dist_comm p w] at h2
    exact hm M hj hj' hj0 hd hp (by linarith) (by linarith) w (mem_ball.mpr hp')
  refine (race_step (y := y) (E := hitNear J u L d y) hB hj hj (around_open _ _ _ _)
    (pow_nonneg hq.le M) hb ?_).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq.le M))
  · rintro f ⟨t,ht,h,h',v,hv,hv'⟩
    exact ⟨t,ht,h,h',v,hv,hv',fun _ hs => h' _ ⟨hs.1,hs.2.trans hv.2⟩⟩
  rw [measureReal_def,measureReal_def]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr
  apply measure_mono_ae
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with f h0
  rintro ⟨t,ht,h,h'⟩
  exact ⟨by simp [Z,LandingAux.Y,h0],t,ht,h.1,h'⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux LandingHarmonicLaw AvoidanceAnnulusExit
noncomputable section

def logLoss (a R : ℝ) := Real.log (R/a)/Real.log (3/2)
variable {P : Measure F} [IsProbabilityMeasure P]


lemma outer_miss {a R : ℝ} {y : ℂ} :
    {f : Ω | ∃ u : ℝ, 0 ≤ u ∧ Z y f u ∈ ball (0:ℂ) (2*a) ∧
      ∀ s ∈ Icc 0 u, Z y f s ∉ (ball (0:ℂ) (2*R))ᶜ} ⊆
        (AnnulusHitOuter (2*a) (2*R) y)ᶜ := by
  · rintro f ⟨u,hu,h,h'⟩ ⟨t,ht0,ht,ht'⟩
    rcases lt_or_ge u t with hu'|hu'
    · have h1 : ‖Z y f u‖ < 2*a := by simpa using h
      exact h1.not_gt (ht _ ⟨hu,hu'⟩).1
    have h1 : Z y f t ∈ ball (0:ℂ) (2*R) :=
      not_not.mp (h' t ⟨ht0.le,hu'⟩)
    exact (show ‖Z y f t‖ < 2*R by simpa using h1).ne ht'
lemma annulus_low (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a R : ℝ} (ha : 0 < a) (hr : 4*a < R) {y : ℂ} (hy : y ∈ band a) :
    Real.log (3/2)/Real.log (R/a) ≤ (P.prod P).real (AnnulusHitOuter (2*a) (2*R) y) := by
  have hs : 2*a < 2*R := by linarith
  have h1 : 2*a < ‖y‖ := by linarith [hy.1]
  have h2 : ‖y‖ < 2*R := by linarith [hy.2]
  have h3 := annulusExitProb_eq_log hB (by positivity : 0 < 2*a) hs h1 h2
  have h4 : 2*R/(2*a) = R/a := by field_simp
  rw [h4] at h3
  rw [h3]
  have hl := Real.log_pos ((one_lt_div ha).mpr (show a < R by linarith))
  have h5 : (3:ℝ)/2 ≤ ‖y‖/(2*a) := (le_div_iff₀ (by positivity)).mpr (by linarith [hy.1])
  have h6 := div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h5) hl.le
  exact h6

lemma slice_meas {T : ℂ → Set Ω} (h : MeasurableSet {p : ℂ × Ω | p.2 ∈ T p.1})
    (x : ℂ) : MeasurableSet (T x) :=
  h.preimage ((measurable_const (a := x)).prodMk (measurable_id (α := Ω)))

lemma complement_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℂ → Set Ω} (h : MeasurableSet {p : ℂ × Ω | p.2 ∈ T p.1})
    {y : ℂ} {E : Set Ω} (hs : E ⊆ (T y)ᶜ) {b : ℝ} (he : b ≤ μ.real (T y)) :
    μ.real E ≤ 1-b := by
  exact (measureReal_mono hs).trans ((probReal_compl_eq_one_sub (μ := μ)
    (slice_meas h y)).le.trans (sub_le_sub_left he _))

lemma annulus_return (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a R : ℝ} (ha : 0 < a) (hr : 4*a < R) {y : ℂ} (hy : y ∈ band a) :
    (P.prod P).real {f : Ω | ∃ u : ℝ, 0 ≤ u ∧ Z y f u ∈ ball (0:ℂ) (2*a) ∧
      ∀ s ∈ Icc 0 u, Z y f s ∉ (ball (0:ℂ) (2*R))ᶜ} ≤
      1-Real.log (3/2)/Real.log (R/a) := by
  have hs : 2*a < 2*R := by linarith
  exact complement_bound (T := AnnulusHitOuter (2*a) (2*R)) (y := y)
    (measurableSet_annulusHitOuter hs) (outer_miss (y := y) (a := a) (R := R))
    (annulus_low hB ha hr hy)

lemma returning {K J : Set ℂ} {a R : ℝ} (ha : 0 < a) (hr : 4*a < R)
    (hj : ∀ z ∈ J, a < ‖z‖ → z ∈ K) {y : ℂ} {f : Ω}
    (hf : f ∈ race K R y \ race J R y) :
    ∃ t : ℝ, 0 ≤ t ∧ R < ‖Z y f t‖ ∧ (∀ s ∈ Icc 0 t, Z y f s ∉ K) ∧
      ∃ u ∈ Icc 0 t, Z y f u ∈ ball (0:ℂ) (2*a) ∧
        ∀ s ∈ Icc 0 u, Z y f s ∉ (ball (0:ℂ) (2*R))ᶜ := by
  obtain ⟨⟨h0,t,ht,hh,hstay⟩,hn⟩ := hf
  have hhit : ∃ u ∈ Icc 0 t, Z y f u ∈ closedBall (0:ℂ) a := by
    by_contra! h
    refine hn ⟨h0,t,ht,hh,fun s hs h' => hstay s hs (hj _ h' ?_)⟩
    simpa using h s hs
  obtain ⟨u,hu,h⟩ := hhit
  obtain ⟨hp,hb,hmin⟩ := hitTime_spec isClosed_closedBall
    (show ∃ s : ℝ, 0 ≤ s ∧ Z y f s ∈ closedBall (0:ℂ) a from ⟨u,hu.1,h⟩)
  let v := hitTime (closedBall (0:ℂ) a) y f
  have hv : v ≤ u := le_of_not_gt fun h' => hmin u ⟨hu.1,h'⟩ h
  refine ⟨t,ht,hh,hstay,v,⟨hp,hv.trans hu.2⟩,closedBall_subset_ball
    (by linarith : a < 2*a) hb,?_⟩
  intro s hs hno
  have h1 : 2*R ≤ ‖Z y f s‖ := by simpa using hno
  have h2 : ‖Z y f v‖ ≤ a := by simpa [v] using hb
  have h3 : s < v := lt_of_le_of_ne hs.2 (fun e => by rw [e] at h1;linarith)
  refine hn ⟨h0,s,hs.1,by linarith,?_⟩
  intro w hw h'
  have hw' := hw.2.trans_lt h3
  apply hstay _ ⟨hw.1,hw'.le.trans (hv.trans hu.2)⟩
  exact hj _ h' (by simpa using hmin w ⟨hw.1,hw'⟩)

lemma allow_returns (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {K J : Set ℂ} (hK : IsClosed K) {a R B : ℝ} (ha : 0 < a) (hr : 4*a < R)
    (hj : ∀ z ∈ J, a < ‖z‖ → z ∈ K)
    (hb : 0 ≤ B) (h : ∀ z ∈ band a, (P.prod P).real (race J R z) ≤ B)
    {y : ℂ} (hy : ‖y‖ ≤ 2*a) :
    (P.prod P).real (race K R y) ≤ logLoss a R * B := by
  let μ := P.prod P
  let S := insert (0:ℝ) ((fun z => μ.real (race K R z)) '' band a)
  let M := sSup S
  have h0 : (0:ℝ) ∈ S := mem_insert _ _
  have hbdd : BddAbove S := by
    refine ⟨1,?_⟩
    rintro b (rfl|⟨z,_,rfl⟩)
    · norm_num
    exact measureReal_le_one
  have hm : 0 ≤ M := le_csSup hbdd h0
  have hu (z) (hz : z ∈ band a) : μ.real (race K R z) ≤ M :=
    le_csSup hbdd (Or.inr ⟨z,hz,rfl⟩)
  have hv (z) (hz : z ∈ ball (0:ℂ) (2*a)) : μ.real (race K R z) ≤ M :=
    race_band hB hK ha hr hm hu (by simpa using (mem_ball.mp hz).le)
  refine (race_band hB hK ha hr hm hu hy).trans ?_
  have hw : M ≤ B + (1-Real.log (3/2)/Real.log (R/a))*M := by
    refine csSup_le ⟨0,h0⟩ ?_
    rintro w (rfl|⟨z,hz,rfl⟩)
    · have h1 : 0 ≤ 1-Real.log (3/2)/Real.log (R/a) := by
        have h2 := Real.log_le_log (show (0:ℝ) < 3/2 by norm_num)
          ((le_div_iff₀ ha).mpr (show 3/2*a ≤ R by linarith))
        exact sub_nonneg.mpr ((div_le_one (by linarith [Real.log_pos (show (1:ℝ) < 3/2 by norm_num)])).mpr h2)
      exact add_nonneg hb (mul_nonneg h1 hm)
    have h1 := race_step (y := z) (E := race K R z \ race J R z) hB hK
      (isOpen_ball (x := (0:ℂ)) (ε := 2*R)).isClosed_compl
      (isOpen_ball (x := (0:ℂ)) (ε := 2*a)) hm hv (fun _ hf => returning ha hr hj hf)
    exact (measureReal_mono (show race K R z ⊆ race J R z ∪ (race K R z \ race J R z) from
      fun _ hf => or_iff_not_imp_left.mpr fun hn => ⟨hf,hn⟩)).trans
      ((measureReal_union_le _ _).trans (add_le_add (h z hz)
        (h1.trans (mul_le_mul_of_nonneg_right (annulus_return hB ha hr hz) hm))))
  have h1 : Real.log (3/2)/Real.log (R/a)*M ≤ B := by linarith
  have h2 := Real.log_pos (show (1:ℝ) < 3/2 by norm_num)
  have h3 := Real.log_pos ((one_lt_div ha).mpr (show a < R by linarith))
  rw [div_mul_eq_mul_div,div_le_iff₀ h3] at h1
  rw [logLoss,div_mul_eq_mul_div,le_div_iff₀ h2]
  linarith

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube LandingAux LandingHarmonicLaw
noncomputable section

lemma gate_dist {z c : ℂ} (hc : c ≠ 0) :
    dist (z/c) 1 = dist z c/‖c‖ := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,← norm_div,sub_div,div_self hc]

lemma cap_grid {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ s : Finset ℂ, (s.card:ℝ) ≤ (4*Real.pi+2)/r ∧ (∀ c ∈ s, ‖c‖ = R) ∧
    ∀ z : ℂ, ‖z‖ = R → ∃ c ∈ s, z ∈ gate c r := by
  classical
  let n := ⌈4*Real.pi/r⌉₊+1
  let a := fun i : ℕ => -Real.pi + i*(r/2)
  let f := fun i => (R:ℂ)*Complex.exp (I*a i)
  have hf (i) : ‖f i‖ = R := by
    rw [show f i = _ from rfl,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hR,
      norm_exp_I_mul_ofReal,mul_one]
  refine ⟨(Finset.range n).image f,?_,?_,?_⟩
  · have h1 : ((Finset.image f (Finset.range n)).card:ℝ) ≤ n := by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range n)
    refine h1.trans ?_
    have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*Real.pi/r)
    have h3 := (lt_div_iff₀ hr).mp (show (⌈4*Real.pi/r⌉₊:ℝ)-1 < 4*Real.pi/r by linarith)
    rw [le_div_iff₀ hr]
    unfold n
    push_cast
    linarith
  · intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact hf i
  intro z hz
  let i := ⌊(z.arg+Real.pi)/(r/2)⌋₊
  have h0 : 0 < z.arg+Real.pi := by linarith [neg_pi_lt_arg z]
  have h1 := (le_div_iff₀ (half_pos hr)).mp (Nat.floor_le (div_pos h0 (half_pos hr)).le)
  have h2 := (div_lt_iff₀ (half_pos hr)).mp (Nat.lt_floor_add_one ((z.arg+Real.pi)/(r/2)))
  have h3 : i ≤ ⌈4*Real.pi/r⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil _)
    rw [le_div_iff₀ hr]
    unfold i;linarith [arg_le_pi z]
  refine ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h3)),?_⟩
  change dist (z/f i) 1 < r/2
  rw [gate_dist (norm_pos_iff.mp (hR.trans_eq (hf i).symm)),hf,div_lt_iff₀ hR]
  have h4 : |z.arg-a i| < r/2 := by
    unfold a i
    rw [abs_lt]
    constructor <;> linarith
  have h5 : z = (R:ℂ)*Complex.exp (I*z.arg) := by
    rw [← hz,mul_comm I,Complex.norm_mul_exp_arg_mul_I]
  have h6 := (phase_dist z.arg (a i)).trans_lt h4
  calc
    dist z (f i) = R*dist (Complex.exp (I*z.arg)) (Complex.exp (I*a i)) := by
      rw [dist_eq_norm_sub,dist_eq_norm_sub,show z-f i = (R:ℂ)*
        (Complex.exp (I*z.arg)-Complex.exp (I*a i)) by rw [mul_sub,← h5],
        norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hR]
    _ < _ := by rw [mul_comm (r/2)]; exact mul_lt_mul_of_pos_left h6 hR

def liftSet (K : Set ℂ) (c : ℂ) := (fun z => z/c) '' K

lemma lift_mem {K : Set ℂ} {c z : ℂ} (hc : c ≠ 0) :
    z ∈ liftSet K c ↔ z*c ∈ K := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rwa [div_mul_cancel₀ _ hc]
  exact fun h => ⟨z*c,h,mul_div_cancel_right₀ _ hc⟩

def clears (K : Set ℂ) (r : ℝ) (c : ℂ) :=
  ∀ z ∈ ball (1:ℂ) (4*r), z ∉ liftSet K c

lemma gate_clear {J : Set ℂ} {v c : ℂ} {d r : ℝ} (hc : c ≠ 0)
    (h : v ∈ gate c r) (hs : 5*r*‖c‖ ≤ d) (hr : 0 < r)
    (hno : ∀ p ∈ J, d ≤ dist v p) : clears J r c := by
  rintro _ hz ⟨p,hp,rfl⟩
  change dist (v/c) 1 < r/2 at h
  rw [gate_dist hc,div_lt_iff₀ (norm_pos_iff.mpr hc)] at h
  have h1 : dist (p/c) 1 < 4*r := hz
  rw [gate_dist hc,div_lt_iff₀ (norm_pos_iff.mpr hc)] at h1
  linarith [dist_triangle v c p,dist_comm p c,hno p hp,mul_pos hr (norm_pos_iff.mpr hc)]

def farGate (J : Set ℂ) (r : ℝ) (y c : ℂ) : Set Ω :=
  {f | clears J r c ∧ f ∈ thru (liftSet J c) c r y}

lemma split_radius {J : Set ℂ} {u L d r : ℝ} {s : Finset ℂ}
    (hl : 0 < L) (hu : L ≤ u) (hr : 0 < r) (hd : 5*r*(u+L/2) ≤ d)
    (hs : ∀ c ∈ s, ‖c‖ = u+L/2)
    (hg : ∀ z : ℂ, ‖z‖ = u+L/2 → ∃ c ∈ s, z ∈ gate c r)
    {y : ℂ} (hy : ‖y‖ < u) :
    race J (u+L) y ⊆ hitNear J u L d y ∪ ⋃ c ∈ s, farGate J r y c := by
  rintro f ⟨h0,t,ht,hh,hstay⟩
  let R := u+L/2
  have hR : 0 < R := by unfold R; linarith
  let K := (ball (0:ℂ) R)ᶜ
  have he : Z y f t ∈ K := by simpa [K,R] using (show u+L/2 ≤ ‖Z y f t‖ by linarith)
  obtain ⟨hp,hK,hmin⟩ := hitTime_spec isOpen_ball.isClosed_compl
    (show ∃ v : ℝ, 0 ≤ v ∧ Z y f v ∈ K from ⟨t,ht,he⟩)
  let v := hitTime K y f
  have hv : v ≤ t := le_of_not_gt fun h => hmin t ⟨ht,h⟩ he
  have hl' : R ≤ ‖Z y f v‖ := by simpa [v,K] using hK
  have h0' : ‖Z y f 0‖ < R := by rw [h0]; unfold R; linarith
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hp ((continuous_Y y f).norm.continuousOn)
    (show R ∈ Icc ‖Z y f 0‖ ‖Z y f v‖ from ⟨h0'.le,hl'⟩)
  have hm (b : ℝ) (hb : b ∈ Ico 0 v) : ‖Z y f b‖ < R := by simpa [K] using hmin b hb
  have heq : a = v := le_antisymm ha.2
    (le_of_not_gt fun h => (hm a ⟨ha.1,h⟩).ne ha')
  have h₁ : ‖Z y f v‖ = u+L/2 := heq ▸ ha'
  have h₂ : 0 < v := lt_of_le_of_ne hp fun h => h0'.ne (h.symm ▸ h₁)
  by_cases hnear : ∃ p ∈ J, dist (Z y f v) p < d
  · left
    exact ⟨t,ht,hh,hstay,v,⟨h₂.le,hv⟩,by linarith,by linarith,hnear⟩
  right
  push Not at hnear
  obtain ⟨c,hc,hg'⟩ := hg _ h₁
  have hc' := hs c hc
  have hn := norm_pos_iff.mp (hR.trans_eq hc'.symm)
  refine mem_iUnion₂.mpr ⟨c,hc,gate_clear hn hg' (by rwa [hc']) hr hnear,h0,v,h₂,?_,hg',?_⟩
  · rw [norm_div,h₁,← hc',div_self (norm_pos_iff.mpr hn).ne']
  intro b hb
  refine ⟨in_disk.mpr ?_,?_⟩
  · rw [norm_div,div_lt_one (norm_pos_iff.mpr hn),hc']; exact hm _ hb
  rw [lift_mem hn,div_mul_cancel₀ _ hn]
  exact hstay b ⟨hb.1,hb.2.le.trans hv⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube
noncomputable section

structure Block (J : Set ℂ) (a S : ℝ) (o : ℂ) (f : Trio) : Prop where
  comp : IsCompact J
  conn : IsConnected J
  contains : ball (0:ℂ) a ⊆ J
  spans : ∃ w ∈ J, 2*S ≤ ‖w‖
  seen : ∀ c : ℂ, S ≤ ‖c‖ → ‖c‖ ≤ 2*S → travels (disk ∩ liftSet J c) c o f

def Awards (μ : Measure Ω) (o : ℂ) (a S B : ℝ) :=
  ∀ c : ℂ, S ≤ ‖c‖ → ‖c‖ ≤ 2*S → Award μ c o (a/‖c‖) (4*a/S) B

def PriceStep (μ : Measure Ω) (o : ℂ) (a S u L q cost : ℝ) :=
  ∃ g : Trio → ℝ, Integrable g (three μ) ∧ (∀ f, 0 ≤ g f) ∧
    (∫ f, g f ∂(three μ)) ≤ cost ∧
    ∀ f J, Block J a S o f → ∀ y ∈ band a,
      μ.real (race J (u+L) y) ≤ μ.real (race J u y)*q + g f

variable {P : Measure F} [IsProbabilityMeasure P]

lemma far_budget (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a S B r : ℝ} (ha : 0 < a) (hS : 32*a ≤ S)
    {o : ℂ} (h : Awards (P.prod P) o a S B)
    (hr : 0 < r) (hr' : r < 1/64) {c : ℂ} (h₁ : S ≤ ‖c‖) (h₂ : ‖c‖ ≤ 2*S) :
    ∃ g : Trio → ℝ, Integrable g (three (P.prod P)) ∧ (∀ f, 0 ≤ g f) ∧
      (∫ f, g f ∂(three (P.prod P))) ≤ 1024*B ∧
      ∀ f J, Block J a S o f → ∀ y ∈ band a,
        (P.prod P).real (farGate J r y c) ≤ g f := by
  obtain ⟨g,hg,hg0,hgi,hgf⟩ := h c h₁ h₂
  have hs : 0 < S := by linarith
  have hc := hs.trans_le h₁
  have hn := norm_pos_iff.mp hc
  refine ⟨fun f => 1024*g f,hg.const_mul _,fun _ => mul_nonneg (by norm_num) (hg0 _),?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hgi (by norm_num)
  intro f J hj y hy
  by_cases hcl : clears J r c
  · have hcomp : IsCompact (liftSet J c) := hj.comp.image (continuous_id.div_const c)
    have hcon : IsConnected (liftSet J c) :=
      hj.conn.image _ (continuous_id.div_const c).continuousOn
    have hspan : (diskᶜ ∩ liftSet J c).Nonempty := by
      obtain ⟨w,hw,h₃⟩ := hj.spans
      refine ⟨w/c,?_,mem_image_of_mem _ hw⟩
      rw [mem_compl_iff,in_disk,norm_div,not_lt,one_le_div hc]
      exact h₂.trans h₃
    have hp : ball (0:ℂ) (a/‖c‖) ⊆ liftSet J c := by
      intro z hz
      rw [lift_mem hn]
      apply hj.contains
      rw [mem_ball,dist_zero_right,norm_mul]
      exact (lt_div_iff₀ hc).mp (by simpa using hz)
    have hy' : ‖y/c‖ ≤ 4*a/S := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hy.2.le hs h₁
    exact (measureReal_mono (show farGate J r y c ⊆ thru (liftSet J c) c r y from
      fun _ hz => hz.2)).trans (thru_bound hB hcomp.isClosed hcon hspan hn hr hr'
      (div_pos ha hc) hp hy' ((div_le_iff₀ hs).mpr (by linarith)) hcl
      (hj.seen c h₁ h₂) (hg0 f) (hgf f))
  have he : farGate J r y c = ∅ := by ext; simp [farGate,hcl]
  rw [he,measureReal_empty]
  exact mul_nonneg (by norm_num) (hg0 _)

lemma price_step (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a S B r : ℝ} (ha : 0 < a) (hS : 32*a ≤ S)
    {o : ℂ} (h : Awards (P.prod P) o a S B) (hb : 0 ≤ B)
    {q : ℝ} (hq : 0 < q) (hm : NearLaw (P.prod P) q)
    {u L d : ℝ} {M : ℕ} (hl : 0 < L) (hu : L ≤ S) (hu' : S ≤ u) (hu'' : u+L ≤ 2*S)
    (hd : 0 < d) (hm' : 64^M*d ≤ L/32) (hr : 0 < r) (hr' : r < 1/64)
    (hd' : 5*r*(2*S) ≤ d) :
    PriceStep (P.prod P) o a S u L (q^M) ((4*Real.pi+2)/r*(1024*B)) := by
  have h₀ : 0 < u+L/2 := by linarith
  obtain ⟨s,hc,hs,hg⟩ := cap_grid h₀ hr (by linarith)
  have h₁ : ∀ c ∈ s, S ≤ ‖c‖ := fun c hc => by rw [hs _ hc]; linarith
  have h₂ : ∀ c ∈ s, ‖c‖ ≤ 2*S := fun c hc => by rw [hs _ hc]; linarith
  choose! g hi hnn hint hg' using fun c hc => far_budget hB ha hS h hr hr' (h₁ c hc) (h₂ c hc)
  refine ⟨fun f => ∑ c ∈ s, g c f,integrable_finsetSum s hi,
    fun _ => Finset.sum_nonneg fun _ hc => hnn _ hc _,?_,?_⟩
  · rw [integral_finsetSum s hi]
    apply (Finset.sum_le_sum hint).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  intro f J hj y hy
  have hy' : ‖y‖ < u := by linarith [hy.2]
  have h₃ : 5*r*(u+L/2) ≤ d :=
    (mul_le_mul_of_nonneg_left (by linarith : u+L/2 ≤ 2*S) (by positivity : 0 ≤ 5*r)).trans hd'
  exact (measureReal_mono (split_radius (J := J) hl (hu.trans hu') hr h₃ hs hg hy')).trans
    ((measureReal_union_le _ _).trans (add_le_add
      (near_step hB hq hm hj.comp.isClosed hj.conn (hj.contains (mem_ball_self ha))
        hl (hu.trans hu') hd hm' y)
      ((measureReal_biUnion_finset_le s (farGate J r y)).trans
        (Finset.sum_le_sum fun c hc => hg' c hc f J hj y hy))))


def Multi (μ : Measure Ω) (o : ℂ) (a S R cost : ℝ) :=
  ∃ g : Trio → ℝ, Integrable g (three μ) ∧ (∀ f, 0 ≤ g f) ∧
    (∫ f, g f ∂(three μ)) ≤ cost ∧
    ∀ f J, Block J a S o f → ∀ y ∈ band a, μ.real (race J R y) ≤ g f

lemma multi {μ : Measure Ω} [IsProbabilityMeasure μ] {o : ℂ} {a S L Q x : ℝ}
    (hq : 0 < Q) (hq' : Q ≤ 1) (hx : 0 ≤ x) (n : ℕ)
    (h : ∀ i : ℕ, i < n → PriceStep μ o a S (S+i*L) L Q x) :
    Multi μ o a S (S+n*L) (n*x+Q^n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1,integrable_const _,fun _ => zero_le_one,by simp,
      fun _ _ _ _ _ => measureReal_le_one⟩
  | succ n ih =>
    obtain ⟨g,hg,hg0,hgi,hgf⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨j,hj,hj0,hji,hjf⟩ := h n n.lt_succ_self
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    refine ⟨fun f => g f*Q+j f,(hg.mul_const Q).add hj,fun _ => add_nonneg (mul_nonneg (hg0 _) hq.le) (hj0 _),?_,?_⟩
    · rw [integral_add (hg.mul_const Q) hj,integral_mul_const,pow_succ]
      linarith only [hji,mul_le_mul_of_nonneg_right hgi hq.le,
        mul_le_of_le_one_right (by positivity : 0 ≤ (n:ℝ)*x) hq']
    exact fun f J h₁ y h₂ => (hjf f J h₁ y h₂).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (hgf f J h₁ y h₂) hq.le) _)

def overhead (N : ℕ) := N*(4*Real.pi+2)*4096*N*1024

lemma multi_scale (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a S B : ℝ} (ha : 0 < a) (hS : 32*a ≤ S)
    {o : ℂ} (h : Awards (P.prod P) o a S B) (hb : 0 ≤ B)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hm : NearLaw (P.prod P) q)
    {N : ℕ} (hn : 0 < N) (M : ℕ) :
    Multi (P.prod P) o a S (2*S) (overhead N*64^M*B+(q^N)^M) := by
  have hs : 0 < S := by linarith
  have hn₀ : (1:ℝ) ≤ N := by exact_mod_cast hn
  let L := S/N
  have hl : 0 < L := by unfold L; positivity
  have hl' : (N:ℝ)*L = S := mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)
  let d := L/32/64^M
  let r := 1/(4096*N*64^M:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/64 := by
    unfold r
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 4096*(N:ℝ)) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64) (n := M))])
  have hd' : 5*r*(2*S) ≤ d := by
    unfold d L r
    field_simp
    linarith
  have hm' : 64^M*d ≤ L/32 := by unfold d; rw [mul_div_cancel₀ _ (by positivity)]
  let x := (4*Real.pi+2)/r*(1024*B)
  have he (i : ℕ) (hi : i < N) :
      PriceStep (P.prod P) o a S (S+i*L) L (q^M) x := by
    have h₂ : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
    apply price_step hB ha hS h hb hq hm hl _ _ _ hd hm' hr hr' hd'
    · exact div_le_self hs.le hn₀
    · exact le_add_of_nonneg_right (by positivity)
    linarith [mul_le_mul_of_nonneg_right h₂ hl.le]
  have hu := multi (pow_pos hq M) (pow_le_one₀ hq.le hq'.le)
    (by unfold x; positivity : 0 ≤ x) N he
  rw [hl',← two_mul,← pow_mul,Nat.mul_comm,pow_mul] at hu
  have heq : N*x = overhead N*64^M*B := by unfold x r overhead; rw [div_div_eq_mul_div,div_one]; ring
  rwa [heq] at hu

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
