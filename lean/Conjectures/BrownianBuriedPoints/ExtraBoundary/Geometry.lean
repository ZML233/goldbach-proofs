import Conjectures.BrownianBuriedPoints.ExtraBoundary.Arms
import Conjectures.BrownianBuriedPoints.ContinuousFront.Offsite
import Conjectures.BrownianBuriedPoints.Clock.Samples

-- SPDX-License-Identifier: Apache-2.0

section
/-! A compact arc avoiding a distinguished end gives one connected region of clear caps. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

lemma closed_arc {ι : Type} [Finite ι] {x : ι → ℂ}
    (hx : ∀ i, x i ∈ circ) (hn : ∀ i, x i ≠ -1) :
    ∃ J : Set ℂ, IsCompact J ∧ IsPreconnected J ∧ 1 ∈ J ∧ (∀ i, x i ∈ J) ∧
      J ⊆ circ ∧ (-1:ℂ) ∉ J := by
  obtain ⟨R,hR⟩ := (finite_range (fun i => |coord (-x i)|)).bddAbove
  let g := fun t => -point t
  have hc : Continuous g := point_cont.neg
  let I := Icc (-|R|) |R|
  refine ⟨g '' I,isCompact_Icc.image hc,isPreconnected_Icc.image _ hc.continuousOn,
    ⟨0,⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩,?_⟩,?_,?_,?_⟩
  · simp [g,point,cay_zero]
  · intro i
    refine ⟨coord (-x i),abs_le.mp ((hR (mem_range_self i)).trans (le_abs_self _)),?_⟩
    have h : -x i ∈ circ := by rw [on_circ,norm_neg,on_circ.mp (hx i)]
    have h' : -x i ≠ 1 := by simpa [neg_eq_iff_eq_neg] using hn i
    rw [show g _ = -point (coord (-x i)) from rfl,point_coord h h',neg_neg]
  · rintro _ ⟨t,_,rfl⟩
    rw [on_circ,norm_neg,on_circ.mp (point_mem _)]
  rintro ⟨t,_,he⟩
  exact point_ne t (neg_injective he)

lemma cap_region {J U : Set ℂ} (hc : IsCompact J) (hp : IsPreconnected J)
    (hj : J ⊆ circ) (h1 : 1 ∈ J) (ho : IsOpen U) (hu : J ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ V ⊆ U ∩ disk ∧ ∀ x ∈ J, Cap V x := by
  obtain ⟨δ,hδ,hd⟩ := hc.exists_thickening_subset_open ho hu
  obtain ⟨r,hr',hr⟩ := exists_between (max_lt zero_lt_one (by linarith : 1-δ < 1))
  obtain ⟨hr₀,hrδ⟩ := max_lt_iff.mp hr'
  let g := fun x : ℂ => (r:ℂ)*x
  have hg (x : ℂ) (hx : x ∈ J) : g x ∈ ball x δ ∩ disk := by
    have h := on_circ.mp (hj hx)
    constructor
    · rw [mem_ball,dist_eq_norm,show g x - x = ((r:ℂ)-1)*x by unfold g; ring,
        norm_mul,h,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hr)]
      linarith
    unfold g
    rw [in_disk,norm_mul,h,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr₀]
    exact hr
  have hs (x : ℂ) (hx : x ∈ J) : ball x δ ∩ disk ⊆ U ∩ disk :=
    inter_subset_inter ((ball_subset_thickening hx _).trans hd) Subset.rfl
  have hi : g '' J ⊆ U ∩ disk := by
    rintro _ ⟨x,hx,rfl⟩
    exact hs x hx (hg x hx)
  let V := connectedComponentIn (U ∩ disk) (g 1)
  have hv : g '' J ⊆ V :=
    (hp.image _ (show Continuous g by unfold g; fun_prop).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ h1) hi
  refine ⟨V,(ho.inter open_disk).connectedComponentIn,isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _,fun x hx => ⟨δ,hδ,?_⟩⟩
  unfold V
  rw [connectedComponentIn_eq (hv (mem_image_of_mem _ hx))]
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.subset_connectedComponentIn
    (hg _ hx) (hs _ hx)

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! A complementary passage in a compact set meeting the outer circle at exactly one point. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

lemma first_cross {g : ℝ → ℝ} (hg : Continuous g) {b R : ℝ} (hb : 0 ≤ b)
    (hl : g 0 < R) (hr : R ≤ g b) :
    ∃ a ∈ Ioc 0 b, g a = R ∧ ∀ u ∈ Ico 0 a, g u < R := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := b)).inter_right (isClosed_le
    (continuous_const (y := R)) hg)
  obtain ⟨a,⟨⟨ha,hab⟩,hga⟩,hm⟩ := hc.exists_isLeast
    ⟨b,right_mem_Icc.mpr hb,hr⟩
  have h₀ : 0 < a := lt_of_le_of_ne ha (fun he => by subst a; exact hl.not_ge hga)
  have he : ∀ u ∈ Ico 0 a, g u < R := by
    intro u hu
    exact lt_of_not_ge fun h => hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans hab⟩,h⟩)
  obtain ⟨v,hv,hh⟩ := intermediate_value_Icc ha hg.continuousOn (show R ∈ Icc _ _ from ⟨hl.le,hga⟩)
  have heq : v = a := hv.2.eq_or_lt.resolve_right fun h => (he v ⟨hv.1,h⟩).ne hh
  exact ⟨a,⟨h₀,hab⟩,heq ▸ hh,he⟩

structure Passage (S : Set ℂ) (p : ℂ) (R : ℝ) where
  y : ℂ
  radius : dist y p = R
  H : Set ℂ
  compact : IsCompact H
  single : ∀ z ∈ H, dist z p = R → z = y
  A : Set ℂ
  in_A : y ∈ A
  sub : A ⊆ H
  off : A ⊆ Sᶜ
  close : p ∈ closure A
  path : IsPathConnected A

lemma passage_exists {f : Ω} {p o : ℂ} (ho : o ∉ T f 1)
    (hp : p ∈ frontier (connectedComponentIn (T f 1)ᶜ o))
    {R : ℝ} (hR : 0 < R) (hRo : R < dist o p) :
    Nonempty (Passage (T f 1) p R) := by
  let G := connectedComponentIn (T f 1)ᶜ o
  have hs : IsClosed (T f 1) := (isCompact_Icc.image (continuous_X f)).isClosed
  have hG : IsOpen G := hs.isOpen_compl.connectedComponentIn
  have hP := hG.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr ho)
  obtain ⟨W,hW,hw,hp'⟩ := LocalAccessMain.local_access_peano hs
    (ContinuousFrontAux.trace_property f zero_le_one) ho hp (half_pos hR)
  obtain ⟨w,hw'⟩ := hW.nonempty
  let U := connectedComponentIn (G ∩ ball p (R/2)) w
  have hu : U ⊆ G ∩ ball p (R/2) := connectedComponentIn_subset _ _
  have hsub : W ⊆ U := hW.isPreconnected.subset_connectedComponentIn hw' hw
  have hU : IsPathConnected U :=
    ((hG.inter isOpen_ball).connectedComponentIn).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr (hw hw'))
  have hj := hP.joinedIn w (hw hw').1 o (mem_connectedComponentIn ho)
  let g := hj.somePath.extend
  have h₀ : g 0 = w := hj.somePath.extend_zero
  have h₁ : g 1 = o := hj.somePath.extend_one
  have hwa := mem_ball.mp (hw hw').2
  obtain ⟨a,ha,hga,hlt⟩ := first_cross (g.continuous.dist (continuous_const (y := p)))
    (b := 1) (R := R) zero_le_one (by simpa [h₀] using hwa.trans (half_lt_self hR))
    (by simpa [h₁] using hRo.le)
  let J := g '' Icc 0 a
  have hJ : IsPathConnected J :=
    ((convex_Icc _ _).isPathConnected (nonempty_Icc.mpr ha.1.le)).image g.continuous
  have hJ' : J ⊆ G := by
    rintro _ ⟨t,ht,rfl⟩
    unfold g
    rw [hj.somePath.extend_apply ⟨ht.1,ht.2.trans ha.2⟩]
    apply hj.somePath_mem
  refine ⟨⟨g a,hga,closedBall p (R/2) ∪ J,
    (isCompact_closedBall _ _).union (isCompact_Icc.image g.continuous),?_,
    U ∪ J,Or.inr ⟨a,right_mem_Icc.mpr ha.1.le,rfl⟩,
    union_subset_union ((hu.trans inter_subset_right).trans ball_subset_closedBall) Subset.rfl,
    (union_subset (hu.trans inter_subset_left) hJ').trans (connectedComponentIn_subset _ _),
    closure_mono (hsub.trans subset_union_left) hp',
    hU.union hJ ⟨w,hsub hw',0,left_mem_Icc.mpr ha.1.le,h₀⟩⟩⟩
  rintro z (hz|⟨u,hu',rfl⟩) he
  · exact False.elim ((mem_closedBall.mp hz).not_gt (by linarith))
  exact congrArg g (hu'.2.eq_or_lt.resolve_right fun hh => (hlt u ⟨hu'.1,hh⟩).ne he)

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Uniform clearance after perturbing the center and the complex radius. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

variable {S : Set ℂ} {p : ℂ} {R : ℝ} (G : Passage S p R)

def Passage.v := p - G.y

lemma Passage.v_norm : ‖G.v‖ = R := by
  rw [Passage.v,← dist_eq_norm,dist_comm,G.radius]

lemma Passage.v_ne (hR : 0 < R) : G.v ≠ 0 := norm_pos_iff.mp (G.v_norm.trans_gt hR)

lemma Passage.arc_clear (hR : 0 < R) {z : ℂ} (hz : z ∈ circ) (hn : z ≠ -1) :
    p + G.v*z ∉ G.H := by
  have he : dist (p+G.v*z) p = R := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,on_circ.mp hz,mul_one,G.v_norm]
  intro h
  have hy := G.single _ h he
  apply hn
  apply mul_left_cancel₀ (G.v_ne hR)
  rw [mul_neg_one]
  unfold Passage.v at *
  linear_combination hy

def Protected (H V : Set ℂ) (q c : ℂ) :=
  q+c ∉ H ∧ ∀ z ∈ V, q+c*z ∉ H

lemma Passage.shelter (hR : 0 < R) {ι : Type} [Finite ι]
    {u : ι → ℂ} (hu : ∀ i, u i ∈ S) (hd : ∀ i, dist (u i) p = R) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPreconnected V ∧ V ⊆ disk ∧ Cap V 1 ∧
      (∀ i, Cap V ((-p+u i)/G.v)) ∧
      ∀ᶠ w : ℂ × ℂ in 𝓝 (p,G.v), Protected G.H V w.1 w.2 := by
  let x := fun i => (-p+u i)/G.v
  have hx (i : ι) : x i ∈ circ := by
    unfold x
    rw [on_circ,norm_div,neg_add_eq_sub,← dist_eq_norm,hd,G.v_norm,div_self hR.ne']
  have hn (i : ι) : x i ≠ -1 := by
    intro h
    have h' := (div_eq_iff (G.v_ne hR)).mp h
    have he : u i = G.y := by
      rw [neg_one_mul] at h'
      unfold Passage.v at h'
      linear_combination h'
    exact G.off G.in_A (he ▸ hu i)
  obtain ⟨J,hc,hp,h1,hx',hj,hj'⟩ := closed_arc hx hn
  let W := {w : (ℂ × ℂ) × ℂ | w.1.1+w.1.2*w.2 ∉ G.H}
  have ho : IsOpen W := G.compact.isClosed.isOpen_compl.preimage
    (show Continuous (fun w : (ℂ × ℂ) × ℂ => w.1.1+w.1.2*w.2) by fun_prop)
  have hs : {(p,G.v)} ×ˢ J ⊆ W := by
    rintro ⟨w,z⟩ ⟨hw,hz⟩
    obtain rfl := mem_singleton_iff.mp hw
    exact G.arc_clear hR (hj hz) (ne_of_mem_of_not_mem hz hj')
  obtain ⟨D,U,hD,hU,hD',hU',h⟩ := generalized_tube_lemma isCompact_singleton hc ho hs
  obtain ⟨V,hV,hv,hv',ha⟩ := cap_region hc hp hj h1 hU hU'
  refine ⟨V,hV,hv,hv'.trans inter_subset_right,ha 1 h1,fun i => ha _ (hx' i),?_⟩
  filter_upwards [hD.mem_nhds (hD' (mem_singleton _))] with w hw
  have hb (z : ℂ) (hz : z ∈ U) : w.1+w.2*z ∉ G.H := h (a := (w,z)) ⟨hw,hz⟩
  exact ⟨by simpa using hb 1 (hU' h1),fun z hz => hb z (hv' hz).1⟩

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Truncate the complementary path at the inner radius and rescale. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

variable {S V : Set ℂ} {p q c : ℂ} {R s : ℝ} (G : Passage S p R)

lemma Passage.cut (hs : 0 < s) (hq : dist p q < s) (hy : 12*s < dist G.y q) :
    ∃ J : Set ℂ, IsCompact J ∧ IsConnected J ∧ G.y ∈ J ∧ J ⊆ G.A ∧
      (∀ z ∈ J, 12*s ≤ dist z q) ∧ ∃ z ∈ J, dist z q = 12*s := by
  obtain ⟨x,hx,hpx⟩ := Metric.mem_closure_iff.mp G.close s hs
  have hxq : dist x q < 12*s := by
    linarith [dist_triangle x p q,dist_comm x p]
  have hj := G.path.joinedIn G.y G.in_A x hx
  let f := hj.somePath.extend
  have h₀ : f 0 = G.y := hj.somePath.extend_zero
  have h₁ : f 1 = x := hj.somePath.extend_one
  obtain ⟨a,ha,he,ht⟩ := first_cross (f.continuous.dist (continuous_const (y := q))).neg
    (R := -(12*s)) zero_le_one (by simpa [h₀] using hy) (by simpa [h₁] using hxq.le)
  have he' : dist (f a) q = 12*s := neg_injective he
  refine ⟨f '' Icc 0 a,isCompact_Icc.image f.continuous,
    (isConnected_Icc ha.1.le).image _ f.continuous.continuousOn,⟨0,left_mem_Icc.mpr ha.1.le,h₀⟩,
    ?_,?_,f a,mem_image_of_mem _ (right_mem_Icc.mpr ha.1.le),he'⟩
  · rintro _ ⟨u,hu,rfl⟩
    unfold f
    rw [hj.somePath.extend_apply ⟨hu.1,hu.2.trans ha.2⟩]
    apply hj.somePath_mem
  rintro _ ⟨u,hu,rfl⟩
  rcases hu.2.eq_or_lt with h|h
  · exact h.symm ▸ he'.ge
  exact (neg_lt_neg_iff.mp (ht u ⟨hu.1,h⟩)).le

lemma Passage.channel (hs : 0 < s) (hq : dist p q < s) (hc : c ≠ 0)
    (hl : 12*s < ‖c‖) (hy : ‖c‖ < dist G.y q) (hv : V ⊆ disk)
    (hp : Protected G.H V q c) :
    ∃ B : Channel, eligible c s B ∧ V ⊆ disk \ B.K ∧ ∀ z ∈ S, (-q+z)/c ∉ B.K := by
  obtain ⟨J,hJ,hcJ,hy',hsJ,hd,x,hx,he⟩ := G.cut hs hq (hl.trans hy)
  let u := fun z : ℂ => (-q+z)/c
  have hu : Continuous u := by unfold u; fun_prop
  have hi (z : ℂ) : c * u z = -q + z := mul_div_cancel₀ _ hc
  have hi' (z : ℂ) : q+c*u z = z := by rw [hi]; abel
  have hn (z : ℂ) : ‖c * u z‖ = dist z q := by rw [hi,neg_add_eq_sub,dist_eq_norm]
  have hn' (z : ℂ) : ‖u z‖ = dist z q/‖c‖ := by
    unfold u
    rw [norm_div,neg_add_eq_sub,dist_eq_norm]
  obtain ⟨w,hw,hw'⟩ := hcJ.isPreconnected.intermediate_value hx hy'
    (continuous_id.dist (continuous_const (y := q))).continuousOn
      (show ‖c‖ ∈ Icc (dist x q) (dist G.y q) from ⟨he.trans_le hl.le,hy.le⟩)
  change dist w q = ‖c‖ at hw'
  have hc' := norm_pos_iff.mpr hc
  have hwc : u w ∈ circ := on_circ.mpr (by rw [hn',hw',div_self hc'.ne'])
  have hm (z : ℂ) (hz : z ∈ u '' J) : 8*s < ‖c*z‖ := by
    obtain ⟨b,hb,rfl⟩ := hz
    rw [hn]
    linarith [hd b hb]
  have ha (z : ℂ) (hz : z ∈ u '' J) : q+c*z ∈ G.H := by
    obtain ⟨b,hb,rfl⟩ := hz
    rw [hi']
    exact G.sub (hsJ hb)
  have h₀ : 0 ∉ u '' J := by
    intro h
    have := hm _ h
    rw [mul_zero,norm_zero] at this
    linarith
  have h₁ : 1 ∉ u '' J := by
    intro h
    exact hp.1 (by simpa using ha _ h)
  let B : Channel := ⟨u '' J,hJ.image hu,hcJ.image _ hu.continuousOn,
    ⟨u w,hwc,mem_image_of_mem _ hw⟩,h₀,h₁⟩
  refine ⟨B,⟨?_,u x,mem_image_of_mem _ hx,?_⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rcases hz with hz|hz
    · rw [norm_mul,on_circ.mp hz,mul_one]
      linarith
    exact hm _ hz
  · rw [hn',he]
    exact div_le_div_of_nonneg_right (by linarith) hc'.le
  · exact fun z hz => ⟨hv hz,fun h => hp.2 z hz (ha z h)⟩
  intro z hz h
  obtain ⟨x',hx',hu'⟩ := h
  have hh : x' = z := (hi' x').symm.trans ((congrArg (fun y => q+c*y) hu').trans (hi' z))
  exact G.off (hsJ hx') (hh.symm ▸ hz)

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! A countable choice of margins between the visit windows. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

lemma duration_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ z : Duration, (z.val:ℝ) ∈ Ioo a b := by
  let u : ℝ≥0 := ⟨a,ha⟩
  let v : ℝ≥0 := ⟨b,ha.trans hab.le⟩
  obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show u < v from hab))
  exact ⟨⟨_,mem_range_self i⟩,hi⟩

variable {m : ℕ} {t : Fin m → ℝ} {g : ℝ}

def spans (g : ℝ) (t : Fin m → ℝ) :=
  (∀ i, 2*g < t i ∧ t i+2*g < 1) ∧ ∀ i j, i < j → t j+3*g < t i

lemma spans_near {α : Type} {l : Filter α} {b : α → ℝ} {r : α → Fin m → ℝ}
    (h : spans g t) (hb : Tendsto b l (𝓝 g)) (hr : ∀ i, Tendsto (fun n => r n i) l (𝓝 (t i))) :
    ∀ᶠ n in l, spans (b n) (r n) := by
  apply Eventually.and
  · refine eventually_all.mpr fun i => ?_
    exact ((hb.const_mul 2).eventually_lt (hr i) (h.1 i).1).and
      (((hr i).add (hb.const_mul 2)).eventually (gt_mem_nhds (h.1 i).2))
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i < j
  · exact (((hr j).add (hb.const_mul 3)).eventually_lt (hr i) (h.2 i j hij)).mono
      fun _ hn _ => hn
  exact .of_forall fun _ h' => (hij h').elim

lemma choose_gap (ht : ∀ i, t i ∈ Ioo (0:ℝ) 1) (ha : StrictAnti t) :
    ∃ G : Duration, 0 < G.val ∧ spans (G.val:ℝ) t := by
  have h₀ : spans 0 t := by
    simpa [spans] using And.intro (fun i => (ht i)) (show ∀ i j, i < j → t j < t i from
      fun _ _ hij => ha hij)
  have h : ∀ᶠ b in 𝓝 (0:ℝ), spans b t := spans_near
    (r := fun _ : ℝ => t) h₀ tendsto_id (fun _ => tendsto_const_nhds)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨G,hG⟩ := duration_between le_rfl hε
  refine ⟨G,hG.1,he ?_⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hG.1]
  exact hG.2

lemma spaced_list {g : ℝ≥0} {e : Fin m → Stamp}
    (ha : ∀ i, (g:ℝ) ≤ (e i).t-(e i).a)
    (hb : ∀ i j, i < j → (e j).t+(e j).b+g ≤ (e i).t-(e i).a) :
    spaced g (List.ofFn e) := by
  induction m with
  | zero => simp [spaced]
  | succ m ih =>
    rw [List.ofFn_succ,spaced]
    refine ⟨ha 0,?_,ih (fun i => ha i.succ) (fun i j h => hb _ _ (Fin.succ_lt_succ_iff.mpr h))⟩
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact hb 0 i.succ (show (0:ℕ) < i.val+1 from Nat.succ_pos _)

lemma spans.spaced {R : Profile m} (ht : spans (R.g.val:ℝ) t)
    (ha : ∀ i, ((R.a i).val:ℝ) < R.g.val) (hb : ∀ i, ((R.b i).val:ℝ) < R.g.val) :
    spaced R.g.val (R.times t) := by
  apply spaced_list
  · intro i
    dsimp
    linarith [(ht.1 i).1,ha i]
  intro i j h
  dsimp
  linarith [ht.2 i j h,ha i,hb j]

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! All the selected forward and backward branches reach a common positive radius. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

variable {f : Ω} {p o : ℂ} {g t₀ R : ℝ} {m : ℕ} {t : Fin m → ℝ}

def branch (b : Bool) (t u : ℝ) := if b then t+u else t-u

@[simp] lemma branch_zero (b : Bool) (t : ℝ) : branch b t 0 = t := by cases b <;> simp [branch]

lemma branch_time (b : Bool) (ht : 2*g < t₀ ∧ t₀+2*g < 1) {u : ℝ} (hu : u ∈ Icc 0 g) :
    branch b t₀ u ∈ Icc (0:ℝ) 1 := by
  cases b <;> simp [branch] <;> constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]

lemma nonconstant_interval (hf : ClockAux.diffuse f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (p : ℂ) :
    ∃ x ∈ Icc a b, X f x ≠ p := by
  by_contra! h
  have hn : volume (Icc a b) = 0 :=
    measure_mono_null (t := {s : ℝ | s ∈ Icc 0 1 ∧ X f s ∈ ({p} : Set ℂ)})
      (fun x hx => ⟨Icc_subset_Icc ha hb hx,mem_singleton_iff.mpr (h x hx)⟩)
      (hf {p} (countable_singleton p))
  rw [Real.volume_Icc] at hn
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hn

lemma branch_move (hf : ClockAux.diffuse f) (hg : 0 < g)
    (ht : 2*g < t₀ ∧ t₀+2*g < 1) (p : ℂ) (b : Bool) :
    ∃ u ∈ Icc 0 g, X f (branch b t₀ u) ≠ p := by
  cases b
  · obtain ⟨x,hx,he⟩ := nonconstant_interval hf (a := t₀-g) (b := t₀)
      (by linarith [ht.1]) (by linarith) (by linarith [ht.2]) p
    exact ⟨t₀-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,by simpa [branch] using he⟩
  obtain ⟨x,hx,he⟩ := nonconstant_interval hf (a := t₀) (b := t₀+g)
    (by linarith [ht.1]) (by linarith) (by linarith [ht.2]) p
  exact ⟨x-t₀,⟨by linarith [hx.1],by linarith [hx.2]⟩,by simpa [branch] using he⟩

def crossed (f : Ω) (p : ℂ) (R g : ℝ) (t : ℝ) (b : Bool) (a : ℝ) :=
  a ∈ Ioc 0 g ∧ dist (X f (branch b t a)) p = R ∧
    ∀ u ∈ Ico 0 a, dist (X f (branch b t u)) p < R

lemma common_radius (hf : ClockAux.diffuse f) (ho : o ≠ p) (hg : 0 < g) (ht : spans g t)
    (hx : ∀ i, X f (t i) = p) :
    ∃ R, 0 < R ∧ R < dist o p ∧ ∀ i b, ∃ a, crossed f p R g (t i) b a := by
  have h : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ i b, ∃ a, crossed f p R g (t i) b a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    obtain ⟨u,hu,hm⟩ := branch_move hf hg (ht.1 i) p b
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (dist_pos.mpr hm))] with R hR hr
    have hc : Continuous (fun s => dist (X f (branch b (t i) s)) p) := by
      cases b <;> unfold branch X <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
    obtain ⟨a,ha,he,he'⟩ := first_cross hc hu.1 (R := R) (by simpa [hx] using hR)
      (le_of_lt hr)
    exact ⟨a,⟨ha.1,ha.2.trans hu.2⟩,he,he'⟩
  obtain ⟨R,hR,hs,ht'⟩ := (h.and ((show ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R from self_mem_nhdsWithin).and
    (show ∀ᶠ R in 𝓝[>] (0:ℝ), R < dist o p from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dist_pos.mpr ho))))).exists
  exact ⟨R,hs,ht',hR⟩

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Choose a time shortly before first reaching the circle. Stability in the center, complex radius and starting time. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

variable {f : Ω} {p v : ℂ} {R g t a : ℝ} {b : Bool} {V : Set ℂ}

lemma split_near {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {x : E} {y : F} {P : E → F → Prop}
    (h : ∀ᶠ w : E × F in 𝓝 (x,y), P w.1 w.2) : ∀ᶠ u in 𝓝 x, ∀ᶠ z in 𝓝 y, P u z := by
  obtain ⟨U,hU,W,hW,hs⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hU] with u hu
  filter_upwards [hW] with z hz
  exact hs (a := (u,z)) ⟨hu,hz⟩

lemma branch_cont (f : Ω) (b : Bool) : Continuous (fun w : ℝ × ℝ => X f (branch b w.1 w.2)) := by
  cases b <;> simp only [branch,Bool.false_eq_true,↓reduceIte] <;> exact
    (continuous_X f).comp (by fun_prop)

lemma before_edge (hc : crossed f p R g t b a) (hv : ‖v‖ = R) (hR : 0 < R)
    (ha : Cap V ((-p+X f (branch b t a))/v)) :
    ∃ L : Duration, (L.val:ℝ) ∈ Ioo 0 a ∧ (-p+X f (branch b t L.val))/v ∈ V := by
  obtain ⟨ε,hε,he⟩ := ha
  have h : Continuous (fun u => (-p+X f (branch b t u))/v) :=
    (continuous_const.add ((branch_cont f b).comp (continuous_const.prodMk continuous_id))).div_const _
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((h.tendsto a) (ball_mem_nhds _ hε))
  obtain ⟨L,hL⟩ := duration_between (le_max_left (0:ℝ) (a-δ))
    (max_lt hc.1.1 (by linarith))
  obtain ⟨hl,hδ'⟩ := max_lt_iff.mp hL.1
  refine ⟨L,⟨hl,hL.2⟩,he ⟨hd ?_,?_⟩⟩
  · rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith,by linarith [hL.2]⟩
  rw [in_disk,norm_div,neg_add_eq_sub,← dist_eq_norm,hv,div_lt_one hR]
  exact hc.2.2 _ ⟨hl.le,hL.2⟩

lemma stay_inside (hc : crossed f p R g t b a) (hv : ‖v‖ = R) {L : ℝ} (hL : L < a) :
    ∀ᶠ w : ℂ × (ℂ × ℝ) in 𝓝 (v,p,t), ∀ u ∈ Icc 0 L,
      dist (X f (branch b w.2.2 u)) w.2.1 < ‖w.1‖ := by
  let U := {z : (ℂ × (ℂ × ℝ)) × ℝ | dist (X f (branch b z.1.2.2 z.2)) z.1.2.1 < ‖z.1.1‖}
  have ho : IsOpen U := isOpen_lt
    (((branch_cont f b).comp (show Continuous
      (fun z : (ℂ × (ℂ × ℝ)) × ℝ => (z.1.2.2,z.2)) by fun_prop)).dist
        (by fun_prop)) (by fun_prop)
  have hs : {(v,p,t)} ×ˢ Icc 0 L ⊆ U := by
    rintro ⟨w,u⟩ ⟨hw,hu⟩
    obtain rfl := mem_singleton_iff.mp hw
    exact (hc.2.2 _ ⟨hu.1,hu.2.trans_lt hL⟩).trans_eq hv.symm
  obtain ⟨W,Z,hW,_,hw,hz,he⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  filter_upwards [hW.mem_nhds (hw (mem_singleton _))] with w hh
  exact fun u hu => he (a := (w,u)) ⟨hh,hz hu⟩

def Ready (μ : Measure Ω) (f : Ω) (V : Set ℂ) (g : ℝ) (b : Bool)
    (L : Duration) (N : ℕ) (c q : ℂ) (t : ℝ) :=
  ∀ (B : Channel) (M : ℕ), N ≤ M → V ⊆ disk \ B.K →
    (∀ z ∈ T f 1, (-q+z)/c ∉ B.K) → (2*g < t ∧ t+2*g < 1) →
    arm μ B c M L.val (fun u => -q+X f (branch b t u))

lemma prepare {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hc : crossed f p R g t b a) (hv : ‖v‖ = R) (hR : 0 < R)
    (ho : IsOpen V) (hp : IsPreconnected V) (h1 : Cap V 1)
    (ha : Cap V ((-p+X f (branch b t a))/v)) :
    ∃ (L : Duration) (N : ℕ), (L.val:ℝ) < g ∧
      ∀ᶠ c in 𝓝 v, ∀ᶠ w : ℂ × ℝ in 𝓝 (p,t), Ready (P.prod P) f V g b L N c w.1 w.2 := by
  obtain ⟨L,hL,hx⟩ := before_edge hc hv hR ha
  obtain ⟨N,_,hn⟩ := uniform_pad hB ho hp h1 hx
  have hl := hL.2.trans_le hc.1.2
  have hv' := norm_pos_iff.mp (hv.trans_gt hR)
  have ht : ContinuousAt (fun w : ℂ × (ℂ × ℝ) =>
      (-w.2.1+X f (branch b w.2.2 L.val))/w.1) (v,p,t) := by
    exact ((continuous_snd.fst.neg.add ((branch_cont f b).comp
      (continuous_snd.snd.prodMk continuous_const))).continuousAt).div
        continuous_fst.continuousAt hv'
  refine ⟨L,N,hl,split_near ?_⟩
  filter_upwards [stay_inside hc hv hL.2,ht.eventually hn,
    (continuous_fst.tendsto (v,p,t)).eventually (eventually_ne_nhds hv')]
    with w hs hy hw
  intro B M hM hV hT htime
  refine ⟨fun u hu => ⟨?_,hT _ ⟨branch b w.2.2 u,branch_time b htime
    ⟨hu.1,hu.2.trans hl.le⟩,rfl⟩⟩,hy B _ _ hw hM hV⟩
  dsimp only
  rw [in_disk,norm_div,neg_add_eq_sub,← dist_eq_norm,div_lt_one (norm_pos_iff.mpr hw)]
  exact hs u hu

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! A common mark can be fixed just inside the nominal circle. -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open Metric hiding mem_nhds_iff
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

lemma choose_direction {v : ℂ} {R : ℝ} (hv : ‖v‖ = R) (hR : 0 < R)
    {P : ℂ → Prop} (h : ∀ᶠ c in 𝓝 v, P c) :
    ∃ c : Direction, c.val ≠ 0 ∧ ‖c.val‖ < R ∧ P c.val := by
  have hn := norm_pos_iff.mp (hv.trans_gt hR)
  obtain ⟨U,hu,ho,hv'⟩ := mem_nhds_iff.mp (h.and (eventually_ne_nhds hn))
  have hc : v ∈ closure (ball (0:ℂ) R) := by
    rw [closure_ball _ hR.ne',mem_closedBall,dist_zero_right,hv]
  obtain ⟨n,⟨h₁,h₂⟩⟩ := (denseRange_denseSeq ℂ).exists_mem_open (ho.inter isOpen_ball)
    (mem_closure_iff_nhds.mp hc _ (ho.mem_nhds hv'))
  rw [mem_ball,dist_zero_right] at h₂
  exact ⟨⟨_,mem_range_self n⟩,(hu h₁).2,h₂,(hu h₁).1⟩

variable {P : Measure F} [IsProbabilityMeasure P]
  {f : Ω} {p : ℂ} {m : ℕ} {t : Fin m → ℝ} {R g : ℝ} {V : Set ℂ}

lemma place_arms (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (G : Passage (T f 1) p R) (hR : 0 < R) (ht : spans g t)
    (hc : ∀ i b, ∃ a, crossed f p R g (t i) b a) :
    ∃ (V : Set ℂ) (c : Direction) (L : Fin m → Bool → Duration) (M : ℕ),
      V ⊆ disk ∧ c.val ≠ 0 ∧ ‖c.val‖ < R ∧ 0 < M ∧
      (∀ᶠ q in 𝓝 p, Protected G.H V q c.val) ∧
      ∀ i b, ((L i b).val:ℝ) < g ∧ ∀ᶠ w : ℂ × ℝ in 𝓝 (p,t i),
        Ready (P.prod P) f V g b (L i b) M c.val w.1 w.2 := by
  choose a ha using hc
  let u : Fin m × Bool → ℂ := fun j => X f (branch j.2 (t j.1) (a j.1 j.2))
  have hu (j : Fin m × Bool) : u j ∈ T f 1 :=
    ⟨_,branch_time _ (ht.1 _) (Ioc_subset_Icc_self (ha j.1 j.2).1),rfl⟩
  obtain ⟨V,ho,hp,hv,h1,hu',hprot⟩ := G.shelter hR hu (fun j => (ha j.1 j.2).2.1)
  choose L N hl hn using fun i b => prepare hB (ha i b) G.v_norm hR ho hp h1 (hu' (i,b))
  have hs : ∀ᶠ c in 𝓝 G.v, ∀ᶠ q in 𝓝 p, Protected G.H V q c :=
    split_near ((continuous_swap.tendsto (G.v,p)).eventually hprot)
  obtain ⟨c,hc₀,hc',hpr,hr⟩ := choose_direction G.v_norm hR
    (hs.and (eventually_all.mpr fun i => eventually_all.mpr fun b => hn i b))
  obtain ⟨M,hM⟩ := (finite_range (fun j : Fin m × Bool => N j.1 j.2)).bddAbove
  refine ⟨V,c,L,M+1,hv,hc₀,hc',Nat.succ_pos _,hpr,?_⟩
  intro i b
  refine ⟨hl i b,?_⟩
  filter_upwards [hr i b] with w hw
  intro B M' hm
  have hle : N i b ≤ M := hM (mem_range_self (i,b))
  exact hw B M' (hle.trans (Nat.le_succ M |>.trans hm))

lemma use_arms (G : Passage (T f 1) p R) (ht : spans g t)
    {μ : Measure Ω} {c : Direction} {L : Fin m → Bool → Duration} {M : ℕ}
    (hv : V ⊆ disk) (hc : c.val ≠ 0) (hc' : ‖c.val‖ < R)
    (hp : ∀ᶠ q in 𝓝 p, Protected G.H V q c.val)
    (hr : ∀ i b, ((L i b).val:ℝ) < g ∧ ∀ᶠ w : ℂ × ℝ in 𝓝 (p,t i),
      Ready μ f V g b (L i b) M c.val w.1 w.2)
    {s : ℕ → ℝ} {q : ℕ → ℂ} {r : ℕ → Fin m → ℝ} (hs : ∀ n, 0 < s n)
    (hs' : Tendsto s atTop (𝓝 0)) (hd : ∀ n, dist p (q n) < s n)
    (hq : Tendsto q atTop (𝓝 p)) (hrt : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 (t i))) :
    ∀ᶠ n in atTop, spans g (r n) ∧ ∃ B, eligible c.val (s n) B ∧ ∀ i b,
      arm μ B c.val M (L i b).val (fun u => -q n+X f (branch b (r n i) u)) := by
  have ht' : ∀ᶠ n in atTop, spans g (r n) := spans_near ht tendsto_const_nhds hrt
  have hready : ∀ᶠ n in atTop, ∀ i b, Ready μ f V g b (L i b) M c.val (q n) (r n i) :=
    eventually_all.mpr fun i => eventually_all.mpr fun b =>
      (hq.prodMk_nhds (hrt i)).eventually (hr i b).2
  have hh := (tendsto_const_nhds (x := G.y)).dist hq
  have hhy : ‖c.val‖ < dist G.y p := hc'.trans_eq G.radius.symm
  have hl : (12:ℝ)*0 < ‖c.val‖ := by simpa using norm_pos_iff.mpr hc
  filter_upwards [ht',hready,hh.eventually (lt_mem_nhds hhy),
    (hs'.const_mul 12).eventually (gt_mem_nhds hl),hq.eventually hp] with n hn hn' hy hl' hp'
  obtain ⟨B,hB,hv',ha⟩ := G.channel (hs n) (hd n) hc hl' hy hv hp'
  exact ⟨hn,B,hB,fun i b => hn' i b B M le_rfl hv' ha (hn.1 i)⟩

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end

section
/-! Every exposed multiple visit in the open interval supplies the required witness. -/
open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
noncomputable section
open ExcursionsBrownianBase ReunionAux 

variable {P : Measure F} [IsProbabilityMeasure P]
  {f : Ω} {p o : ℂ} {m : ℕ} {t : Fin m → ℝ}

lemma exposed_witness (hB : IsBrownianReal (fun t (x : F) => x t) P) (hf : ClockAux.diffuse f)
    (ho : o ∉ T f 1) (hp : p ∈ frontier (connectedComponentIn (T f 1)ᶜ o))
    (hpt : p ∈ T f 1) (ht : ∀ i, t i ∈ Ioo (0:ℝ) 1) (ha : StrictAnti t)
    (hx : ∀ i, X f (t i) = p) : p ∈ witnessed (P.prod P) m f := by
  obtain ⟨g,hg,hgt⟩ := choose_gap ht ha
  obtain ⟨R,hR,hRo,hc⟩ := common_radius hf (ne_of_mem_of_not_mem hpt ho).symm hg hgt hx
  obtain ⟨G⟩ := passage_exists ho hp hR hRo
  obtain ⟨V,c,L,M,hv,hc₀,hc',hM,hh,hr⟩ := place_arms hB G hR hgt hc
  refine ⟨t,fun i => ⟨ht i,hx i⟩,?_⟩
  intro K s q r hs hs' hd hq hrt
  let A : Profile m := ⟨g,fun i => L i false,fun i => L i true,M,K,c⟩
  refine ⟨A,⟨hg,hM,hc₀⟩,rfl,?_⟩
  filter_upwards [use_arms G hgt hv hc₀ hc' hh hr hs hs' hd hq hrt] with n hn
  obtain ⟨hsn,B,hB',ha'⟩ := hn
  exact ⟨spans.spaced (R := A) hsn (fun i => (hr i false).1) (fun i => (hr i true).1),
    B,hB',fun i => ⟨ha' i false,ha' i true⟩⟩

def exterior (f : Ω) (p : ℂ) :=
  ∃ o, o ∉ T f 1 ∧ p ∈ frontier (connectedComponentIn (T f 1)ᶜ o)

lemma exposed_two (hB : IsBrownianReal (fun t (x : F) => x t) P) (hf : ClockAux.diffuse f)
    (hp : exterior f p) {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b)
    (hxa : X f a = p) (hxb : X f b = p) : p ∈ witnessed (P.prod P) 2 f := by
  obtain ⟨o,ho,he⟩ := hp
  apply exposed_witness (t := ![b,a]) hB hf ho he ⟨a,⟨ha.le,(hab.trans hb).le⟩,hxa⟩
  · intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  · rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    exact hab
  intro i
  fin_cases i <;> simp [hxa,hxb]

lemma exposed_three (hB : IsBrownianReal (fun t (x : F) => x t) P) (hf : ClockAux.diffuse f)
    (hp : exterior f p) {a b c : ℝ} (ha : 0 < a) (hc : c < 1) (hab : a < b) (hbc : b < c)
    (hxa : X f a = p) (hxb : X f b = p) (hxc : X f c = p) :
    p ∈ witnessed (P.prod P) 3 f := by
  obtain ⟨o,ho,he⟩ := hp
  apply exposed_witness (t := ![c,b,a]) hB hf ho he ⟨a,⟨ha.le,by linarith⟩,hxa⟩
  · intro i
    fin_cases i <;> simp <;> constructor <;> linarith
  · rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i
    · exact hbc
    exact hab
  intro i
  fin_cases i <;> simp [hxa,hxb,hxc]

end
end Conjectures.BrownianBuriedPoints.ExtraBoundaryAux
end
