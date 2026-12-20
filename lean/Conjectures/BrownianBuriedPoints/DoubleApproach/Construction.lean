import Conjectures.BrownianBuriedPoints.DoubleApproach.Midpoint
import Conjectures.BrownianBuriedPoints.FiniteContact.Perform
import Conjectures.BrownianBuriedPoints.FiniteContact.Radial
import Conjectures.BrownianBuriedPoints.Clock.Motion
import Conjectures.BrownianBuriedPoints.Clock.Series
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Gaussian

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the scratch reductions for DoubleApproach and RootDichotomy,
using community BrownianBuriedPoints lemmas under Apache-2.0.
-/

section
/-
SPDX-License-Identifier: Apache-2.0
The crossing and placement arguments adapt Goldbach community FiniteContact
(Support, Local, Ports, Interlock, Pattern, Route, Place, Perform and Rescale).
Here a piece is an actual connected subset of the buried set. Only the blocking
side is closed in an intersection test. Small translations are allowed so
independent increments can later be placed at their true starting points.
-/
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux IntersectionAux
noncomputable section

def buriedRuns (N : ℝ) (Q : Set ℂ → Prop) : Set Ω :=
  {f | T f 1 ⊆ closedBall 0 N ∧ ∃ C ⊆ KSet (T f 1), IsConnected C ∧ Q C}

lemma pair_support {μ : Measure Ω} (h : 0 < μ event) :
    ∃ (N : ℝ) (x y : ℂ), 0 < N ∧ x ≠ y ∧
      ∀ U : Set (ℂ × ℂ), IsOpen U → (x,y) ∈ U → 0 < μ (buriedRuns N (PairIn U)) := by
  have ht : ∀ᵐ f ∂μ, ∀ n : ℕ, ∀ U ∈ countableBasis (ℂ × ℂ),
      f ∈ buriedRuns n (PairIn U) → 0 < μ (buriedRuns n (PairIn U)) :=
    ae_all_iff.mpr fun _ => (ae_ball_iff (countable_countableBasis _)).mpr fun _ _ =>
      typical_event _ _
  obtain ⟨f,hf,hf'⟩ := sample_pos h ht
  change ¬ IsTotallyDisconnected (KSet (T f 1)) at hf
  unfold IsTotallyDisconnected at hf
  push Not at hf
  obtain ⟨C,hC,hpc,hnt⟩ := hf
  obtain ⟨x,hx,y,hy,hne⟩ := hnt
  have hb : IsCompact (T f 1) := isCompact_Icc.image (continuous_X f)
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall 0).mp hb.isBounded
  obtain ⟨n,hn⟩ := exists_nat_gt (max r 0)
  refine ⟨n,x,y,(lt_of_le_of_lt (le_max_right r 0) hn),hne,?_⟩
  intro U hu hxy
  obtain ⟨V,hv,hxy',hvu⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hxy hu
  apply lt_of_lt_of_le (hf' n V hv ⟨hr.trans (closedBall_subset_closedBall
    ((le_max_left _ _).trans hn.le)),C,hC,⟨⟨x,hx⟩,hpc⟩,x,hx,y,hy,hxy'⟩)
  apply measure_mono
  rintro _ ⟨hb',D,hd,hc,u,hu',v,hv',h⟩
  exact ⟨hb',D,hd,hc,u,hu',v,hv',hvu h⟩

def freePass (μ : Measure Ω) (N : ℝ) (U : Set ℂ) (p q : ℂ) :=
  ∀ᵐ f ∂μ, f ∉ buriedRuns N (fun C => Blocks U p q (closure C))

lemma freePass_trans {μ : Measure Ω} {N : ℝ} {U : Set ℂ}
    (p q s : ℂ) (h : freePass μ N U p q) (h' : freePass μ N U q s) : freePass μ N U p s := by
  filter_upwards [h,h'] with f hf hf'
  rintro ⟨hb,C,hC,hc,hno⟩
  by_cases hq : q ∈ connectedComponentIn (U \ closure C) p
  · apply hf' ⟨hb,C,hC,hc,?_⟩
    change s ∉ connectedComponentIn (U \ closure C) q
    unfold Blocks at hno
    rwa [← connectedComponentIn_eq hq]
  exact hf ⟨hb,C,hC,hc,hq⟩

lemma closure_trace {f : Ω} {C : Set ℂ} (h : C ⊆ KSet (T f 1)) :
    closure C ⊆ T f 1 :=
  closure_minimal (h.trans sdiff_subset) (isCompact_Icc.image (continuous_X f)).isClosed

lemma orientation {μ : Measure Ω} (h : 0 < μ event) :
    ∃ (N : ℝ) (x y : ℂ) (d : Bool), 0 < N ∧ (axis d x).re < (axis d y).re ∧
      ∀ U : Set (ℂ × ℂ), IsOpen U → (x,y) ∈ U → 0 < μ (buriedRuns N (PairIn U)) := by
  obtain ⟨N,x,y,hN,hne,hxy⟩ := pair_support h
  have he : ∃ d : Bool, (axis d x).re ≠ (axis d y).re := by
    by_contra! hc
    exact hne (Complex.ext (hc false) (by simpa [axis] using hc true))
  obtain ⟨d,hd⟩ := he
  rcases lt_or_gt_of_ne hd with hlt|hlt
  · exact ⟨N,x,y,d,hN,hlt,hxy⟩
  refine ⟨N,y,x,d,hN,hlt,fun U hu hyx => ?_⟩
  apply lt_of_lt_of_le (hxy _ (hu.preimage continuous_swap) hyx)
  apply measure_mono
  rintro _ ⟨hb,C,hc,hk,a,ha,b,hd,hab⟩
  exact ⟨hb,C,hc,hk,b,hd,a,ha,hab⟩

lemma strip_block {μ : Measure Ω} (hd : Dense (avoids μ))
    {N : ℝ} {x y : ℂ} {d : Bool} (hlt : (axis d x).re < (axis d y).re)
    (hs : ∀ U : Set (ℂ × ℂ), IsOpen U → (x,y) ∈ U → 0 < μ (buriedRuns N (PairIn U))) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      ∃ p ∈ U ∩ avoids μ, ∃ q ∈ U ∩ avoids μ, ¬freePass μ N U p q := by
  obtain ⟨a,hxa,hay⟩ := exists_rat_btwn hlt
  obtain ⟨b,hab,hby⟩ := exists_rat_btwn hay
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0 : ℂ) N).bddAbove_image
    (continuous_abs.comp (Complex.continuous_im.comp (axis_continuous d))).continuousOn
  have hct := Complex.continuous_im.comp (axis_continuous d)
  let U := strip d a b
  have ho := strip_open d a b
  obtain ⟨p,⟨hp,hp'⟩,hpg⟩ := hd.inter_open_nonempty _
    (ho.inter (isOpen_lt hct (continuous_const (y := -R))))
    ⟨point d a b (-R-1),point_mem _ hab _,by
      change (axis d (point d a b _)).im < -R
      rw [point_im]; linarith⟩
  obtain ⟨q,⟨hq,hq'⟩,hqg⟩ := hd.inter_open_nonempty _
    (ho.inter (isOpen_lt (continuous_const (y := R)) hct))
    ⟨point d a b (R+1),point_mem _ hab _,by
      change R < (axis d (point d a b _)).im
      rw [point_im]; linarith⟩
  refine ⟨U,ho,(strip_convex _ _ _).isPreconnected,p,⟨hp,hpg⟩,q,⟨hq,hqg⟩,?_⟩
  intro hc
  have hct' := Complex.continuous_re.comp (axis_continuous d)
  obtain ⟨f,⟨hf,hrob⟩,hno⟩ := sample_pos (hs _
    ((isOpen_lt hct' (continuous_const (y := (a:ℝ)))).prod
      (isOpen_lt (continuous_const (y := (b:ℝ))) hct')) ⟨hxa,hby⟩) hc
  apply hno
  obtain ⟨C,hsC,hk,u,hu,v,hv,hu',hv'⟩ := hrob
  have hC := closure_trace hsC
  refine ⟨hf,C,hsC,hk,?_⟩
  apply strip_blocks ((isCompact_Icc.image (continuous_X f)).closure_of_subset
    (hsC.trans sdiff_subset)) hk.2.closure (subset_closure hu) (subset_closure hv) hu' hv'
  · intro z hz
    exact lt_of_lt_of_le hp' (neg_le.mp ((neg_le_abs _).trans (hR (mem_image_of_mem _ (hf (hC hz))))))
  · intro z hz
    exact lt_of_le_of_lt ((le_abs_self _).trans (hR (mem_image_of_mem _ (hf (hC hz))))) hq'

lemma close_block {μ : Measure Ω} (hd : Dense (avoids μ))
    {N : ℝ} {x y : ℂ} (hne : x ≠ y) {U : Set ℂ} (ho : IsOpen U)
    (hu : IsPreconnected U)
    (hf : ∃ p ∈ U ∩ avoids μ, ∃ q ∈ U ∩ avoids μ, ¬freePass μ N U p q) :
    ∃ p ∈ U ∩ avoids μ, ∃ q ∈ U ∩ avoids μ, ¬freePass μ N U p q ∧
      (align x y p q).2 ≠ 0 ∧ ∀ z ∈ closedBall (0:ℂ) N, aff (align x y p q) z ∈ U := by
  classical
  obtain ⟨a,ha,b,hb,hn⟩ := hf
  by_contra h
  apply hn
  refine preconnected_local hu hd (freePass_trans (μ := μ) (N := N) (U := U)) ?_ ha hb
  intro z hz
  have hev := tubeAt (isCompact_closedBall (0:ℂ) N) ho
    (g := fun w : ℂ × ℂ => aff (align x y w.1 w.2))
    (by unfold aff align; dsimp; fun_prop (disch := exact sub_ne_zero.mpr hne.symm))
    (a := (z,z)) (fun t _ => by simpa [aff,align] using hz)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨V,hV,hv,hz'⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) (inter_mem hs ht))
  refine ⟨V,hv,hz',?_⟩
  rintro p ⟨hp,hpg⟩ q ⟨hq,hqg⟩
  by_cases he : p = q
  · subst q
    filter_upwards [show ∀ᵐ f ∂μ, p ∉ T f 1 from hpg] with f hf
    rintro ⟨_,hr⟩
    obtain ⟨C,hc,_,hb'⟩ := hr
    exact hb' (mem_connectedComponentIn ⟨(hV hp).1,fun h' => hf (closure_trace hc h')⟩)
  by_contra hn'
  exact h ⟨p,⟨(hV hp).1,hpg⟩,q,⟨(hV hq).1,hqg⟩,hn',
    div_ne_zero (sub_ne_zero.mpr (Ne.symm he)) (sub_ne_zero.mpr hne.symm),
    @hst (p,q) ⟨(hV hp).2.1,(hV hq).2.2⟩⟩

lemma ports_chance {μ : Measure Ω} {p q : ℂ} {U : Set ℂ} {N : ℝ}
    (ho : IsOpen U) (hp : p ∈ U ∩ avoids μ) (hq : q ∈ U ∩ avoids μ)
    (hn : ¬freePass μ N U p q) :
    ∃ r : ℝ, 0 < r ∧ 0 < μ (buriedRuns N (fun C => ports U p q r (closure C))) := by
  have ht : ∀ᵐ f ∂μ, ∀ n : ℕ, f ∈ buriedRuns N (fun C => ports U p q (1/(n+1:ℝ)) (closure C)) →
      0 < μ (buriedRuns N (fun C => ports U p q (1/(n+1:ℝ)) (closure C))) :=
    ae_all_iff.mpr fun _ => typical_event _ _
  by_contra h
  apply hn
  filter_upwards [ht,show ∀ᵐ f ∂μ, p ∉ T f 1 from hp.2,
    show ∀ᵐ f ∂μ, q ∉ T f 1 from hq.2] with f hf hfp hfq
  rintro ⟨hb,hr⟩
  have ho' : IsOpen (U \ T f 1) :=
    ho.sdiff (isCompact_Icc.image (continuous_X f)).isClosed
  obtain ⟨a,ha,hpa⟩ := Metric.isOpen_iff.mp ho' p ⟨hp.1,hfp⟩
  obtain ⟨b,hb',hqb⟩ := Metric.isOpen_iff.mp ho' q ⟨hq.1,hfq⟩
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (lt_min ha hb')
  apply h
  obtain ⟨C,hc,hk,he⟩ := hr
  refine ⟨_,by positivity,hf n ⟨hb,C,hc,hk,?_⟩⟩
  have hs := sdiff_subset_sdiff (Subset.rfl (s := U)) (closure_trace hc)
  exact ⟨he,(ball_subset_ball (hn'.le.trans (min_le_left _ _))).trans (hpa.trans hs),
    (ball_subset_ball (hn'.le.trans (min_le_right _ _))).trans (hqb.trans hs)⟩

structure Clasp (μ : Measure Ω) where
  N : ℝ
  hN : 0 < N
  H : Set ℂ → Prop
  V : Set ℂ → Prop
  hH : 0 < μ (buriedRuns N H)
  hV : 0 < μ (buriedRuns N V)
  w : ℂ × ℂ
  live : w.2 ≠ 0
  cross : ∀ᶠ u in 𝓝 w, ∀ C D, H C → V D → IsConnected D → D ⊆ closedBall 0 N →
    (closure C ∩ (aff u '' D)).Nonempty

lemma clasp_exists {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : 0 < (P.prod P) event) : Nonempty (Clasp (P.prod P)) := by
  obtain ⟨N,x,y,d,hN,hlt,hs⟩ := orientation h
  have hd := dense_avoids hB
  obtain ⟨U,ho,hu,hfar⟩ := strip_block hd hlt hs
  have hne : x ≠ y := fun he => hlt.ne (congrArg (fun z => (axis d z).re) he)
  obtain ⟨p,hp,q,hq,hn,hw,hsub⟩ := close_block hd hne ho hu hfar
  obtain ⟨r,hr,hport⟩ := ports_chance ho hp hq hn
  let w := align x y p q
  have h1 : aff w x = p := by simp [aff,w,align]
  have h2 : aff w y = q := by
    have he := div_mul_cancel₀ (q-p) (sub_ne_zero.mpr hne.symm)
    unfold aff w align
    dsimp
    linear_combination he
  let g (v : (ℂ × ℂ) × (ℂ × ℂ)) := (aff v.1 v.2.1,aff v.1 v.2.2)
  have hg : Continuous g := by unfold g aff; fun_prop
  have he : g (w,(x,y)) ∈ ball p r ×ˢ ball q r := by
    simp only [g,h1,h2]
    exact ⟨mem_ball_self hr,mem_ball_self hr⟩
  obtain ⟨W,hW,A,hA,hg'⟩ := mem_nhds_prod_iff.mp
    (((isOpen_ball.prod isOpen_ball).preimage hg).mem_nhds he)
  obtain ⟨B,hB',hoB,hxy⟩ := mem_nhds_iff.mp hA
  refine ⟨⟨N,hN,_,_,hport,hs B hoB hxy,w,hw,?_⟩⟩
  have hev := tubeAt (isCompact_closedBall (0:ℂ) N) ho (g := aff) (by unfold aff; fun_prop) hsub
  filter_upwards [hW,hev] with u hw' hsub' C D hc hv hk hbd
  obtain ⟨a,ha,b,hb,hab⟩ := hv
  have he' : (aff u a,aff u b) ∈ ball p r ×ˢ ball q r := @hg' (u,(a,b)) ⟨hw',hB' hab⟩
  refine ports_meet hr hc (hk.2.image _ (by unfold aff; fun_prop)) ?_
    ⟨_,mem_image_of_mem _ ha,he'.1⟩ ⟨_,mem_image_of_mem _ hb,he'.2⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hsub' z (hbd hz)

structure Patch (μ : Measure Ω) where
  N : ℝ
  hN : 0 < N
  Q : Set ℂ → Prop
  pos : 0 < μ (buriedRuns N Q)
  a : ℂ
  b : ℂ
  hb : b ≠ 0
  W : Set ℂ
  hw : W ∈ 𝓝 a
  safe : ∀ x ∈ W, ∀ z ∈ closedBall (0:ℂ) N, x + b*z ∈ belt

variable {μ : Measure Ω}

def Patch.piece (A : Patch μ) (r : ℝ) (C : Set ℂ) :=
  ∃ x ∈ A.W, ∃ D : Set ℂ, A.Q D ∧ IsConnected D ∧ D ⊆ closedBall 0 A.N ∧
    C = (fun z => (r:ℂ) * (x + A.b*z)) '' D

structure Pattern (μ : Measure Ω) where
  A : Patch μ
  B : Patch μ
  meet : ∀ᶠ u : ℝ in 𝓝 1, ∀ t : ℝ, ∀ C D, A.piece t C → B.piece (u*t) D → (closure C ∩ D).Nonempty

set_option maxHeartbeats 900000 in
lemma pattern_exists (L : Clasp μ) : Nonempty (Pattern μ) := by
  let a : ℂ := 3/4
  have ha : a ∈ belt := by
    change 1/2 < ‖(3:ℂ)/4‖ ∧ ‖(3:ℂ)/4‖ < 1
    norm_num [norm_div]
  have ho : IsOpen belt := isOpen_Ioo.preimage continuous_norm
  let K := closedBall (0:ℂ) L.N
  have hk : IsCompact K := isCompact_closedBall _ _
  have h1 := tubeAt hk ho (g := fun c : ℝ => fun z => a + (c:ℂ)*z)
    (by fun_prop) (a := 0) (fun _ _ => by simpa using ha)
  have h2 := tubeAt hk ho (g := fun c : ℝ => fun z => (a + (c:ℂ)*L.w.1) + ((c:ℂ)*L.w.2)*z)
    (by fun_prop) (a := 0) (fun _ _ => by simpa using ha)
  obtain ⟨c,hc,hc1,hc2⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    ((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  let b : ℂ := c
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  let d := a + b*L.w.1
  let e := b*L.w.2
  have hA : ∀ᶠ x in 𝓝 a, ∀ z ∈ K, x + b*z ∈ belt :=
    tubeAt hk ho (g := fun x z => x + b*z) (by fun_prop) hc1
  have hB : ∀ᶠ x in 𝓝 d, ∀ z ∈ K, x + e*z ∈ belt :=
    tubeAt hk ho (g := fun x z => x + e*z) (by fun_prop) hc2
  let g (p : ℝ × ℂ × ℂ) := (((p.1:ℂ)*p.2.2-p.2.1)/b,(p.1:ℂ)*e/b)
  have hg : Continuous g := by
    have hr : Continuous (fun p : ℝ × ℂ × ℂ => (p.1:ℂ)) := Complex.continuous_ofReal.comp continuous_fst
    exact (((hr.mul continuous_snd.snd).sub continuous_snd.fst).div_const _).prodMk ((hr.mul continuous_const).div_const _)
  have he : g (1,a,d) = L.w := by
    apply Prod.ext <;> simp only [g,d,e, Complex.ofReal_one,one_mul] <;> field_simp; ring
  have hh := hg.continuousAt (x := (1,a,d))
  rw [ContinuousAt,he] at hh
  obtain ⟨U,hU,W,hW,hcross⟩ := mem_nhds_prod_iff.mp (hh.eventually L.cross)
  obtain ⟨V,hV,Z,hZ,hW'⟩ := mem_nhds_prod_iff.mp hW
  let A : Patch μ := ⟨L.N,L.hN,L.H,L.hH,a,b,hb,_,inter_mem hV hA,fun _ hx => hx.2⟩
  let B : Patch μ := ⟨L.N,L.hN,L.V,L.hV,d,e,mul_ne_zero hb L.live,_,inter_mem hZ hB,fun _ hx => hx.2⟩
  refine ⟨⟨A,B,?_⟩⟩
  filter_upwards [hU] with u hu t C D hC hD
  obtain ⟨x,hx,E,he',_,_,rfl⟩ := hC
  obtain ⟨y,hy,F,hf,hk',hs,rfl⟩ := hD
  have hm := @hcross (u,x,y) ⟨hu,@hW' (x,y) ⟨hx.1,hy.1⟩⟩
  obtain ⟨_,hz,z,hz',rfl⟩ := hm E F he' hf hk' hs
  refine ⟨(t:ℂ) * (x + b*aff (g (u,x,y)) z),?_,z,hz',?_⟩
  · exact (mapsTo_image (fun z => (t:ℂ) * (x + b*z)) E).closure (by fun_prop) hz
  change ((↑(u*t) : ℂ) * (y + e*z)) = (t:ℂ) * (x + b*aff (g (u,x,y)) z)
  simp only [aff,g,Complex.ofReal_mul]
  field_simp
  ring


end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach community FiniteContact constructions. A positive
margin at each end lets us translate a whole annular crossing after sampling it.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

variable {μ : Measure Ω} {P : Measure F} [IsProbabilityMeasure P]
  {s r δ : ℝ} {x : ℂ} {R : Set ℂ → Prop}

lemma join_contact {C D : Set ℂ} (hc : IsPreconnected C)
    (h : (closure C ∩ D).Nonempty) (hd : IsPreconnected D) : IsPreconnected (C ∪ D) := by
  obtain ⟨x,hx,hy⟩ := h
  have hi := hc.subset_closure (subset_insert x C) (insert_subset hx subset_closure)
  rw [show C ∪ D = insert x C ∪ D by rw [insert_union, insert_eq_of_mem (Or.inr hy)]]
  exact hi.union' ⟨x,mem_insert _ _,hy⟩ hd

def prepared (δ : ℝ) (Q : Set ℂ → Prop) (S : Set ℂ) :=
  ∀ v : ℂ, ‖v‖ ≤ δ → ∃ C ⊆ KSet ((fun z => v+z) '' S), Q C

lemma prepared_mono (δ : ℝ) (Q : Set ℂ → Prop) : Monotone (prepared δ Q) := by
  intro S U hs h v hv
  obtain ⟨C,hc,hq⟩ := h v hv
  exact ⟨C,hc.trans (SpliceAux.K_mono (image_mono hs)),hq⟩

def Patch.margin (A : Patch μ) (δ : ℝ) := closedBall A.a (2*δ) ⊆ A.W

inductive Design (μ : Measure Ω) (δ : ℝ) : (Set ℂ → Prop) → Prop
  | one (A : Patch μ) (ha : A.margin δ) (s : ℝ) (hs : s ∈ Icc (1:ℝ) 2) :
      Design μ δ (prepared δ (A.piece s))
  | combine {Q R H : Set ℂ → Prop} (q : Design μ δ Q) (r : Design μ δ R)
      (h : ∀ S, Q S → R S → H S) : Design μ δ H

lemma Patch.info {A : Patch μ} {s : ℝ} {C : Set ℂ} (h : A.piece s C) (hs : 0 < s) :
    IsPreconnected C ∧ ∃ z ∈ C, s/2 < ‖z‖ ∧ ‖z‖ < s := by
  obtain ⟨x,hx,D,_,hd,hbd,rfl⟩ := h
  obtain ⟨z,hz⟩ := hd.1
  refine ⟨hd.2.image _ (by fun_prop),_,mem_image_of_mem _ hz,?_⟩
  have hm := A.safe _ hx z (hbd hz)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  constructor
  · linarith [mul_lt_mul_of_pos_left hm.1 hs]
  · exact mul_lt_of_lt_one_right hs hm.2

def Pattern.route (L : Pattern μ) (s t : ℝ) (C : Set ℂ) :=
  IsPreconnected C ∧ (∃ D ⊆ C, L.A.piece s D) ∧ ∃ E ⊆ C, L.B.piece t E

lemma Pattern.touch (L : Pattern μ) (s : ℝ) (C D : Set ℂ)
    (h : L.A.piece s C) (h' : L.B.piece s D) : (closure C ∩ D).Nonempty :=
  L.meet.self_of_nhds s C D h (by rwa [one_mul])

variable {L : Pattern μ}

lemma Pattern.short (L : Pattern μ) (ha : L.A.margin δ) (hb : L.B.margin δ) {s t : ℝ} (hs : s ∈ Icc (1:ℝ) 2)
    (ht : t ∈ Icc (1:ℝ) 2)
    (hm : ∀ C D, L.A.piece s C → L.B.piece t D → (closure C ∩ D).Nonempty) :
    Design μ δ (prepared δ (L.route s t)) := by
  refine .combine (.one L.A ha s hs) (.one L.B hb t ht) ?_
  intro S h h' v hv
  obtain ⟨C,hc,hpc⟩ := h v hv
  obtain ⟨D,hd,hpd⟩ := h' v hv
  exact ⟨C ∪ D,union_subset hc hd,
    join_contact (Patch.info hpc (by linarith [hs.1])).1 (hm C D hpc hpd)
      (Patch.info hpd (by linarith [ht.1])).1,
    ⟨C,subset_union_left,hpc⟩,D,subset_union_right,hpd⟩

lemma Pattern.join (L : Pattern μ) (s t u : ℝ)
    (h : Design μ δ (prepared δ (L.route s t))) (h' : Design μ δ (prepared δ (L.route t u))) :
    Design μ δ (prepared δ (L.route s u)) := by
  refine .combine h h' ?_
  intro S hs hu v hv
  obtain ⟨C,hc,hpc,⟨A,ha,ha'⟩,B,hb,hb'⟩ := hs v hv
  obtain ⟨D,hd,hpd,⟨E,he,he'⟩,G,hg,hg'⟩ := hu v hv
  obtain ⟨z,hz,hz'⟩ := L.touch _ _ _ he' hb'
  refine ⟨C ∪ D,union_subset hc hd,?_,
    ⟨A,ha.trans subset_union_left,ha'⟩,G,hg.trans subset_union_right,hg'⟩
  rw [union_comm]
  exact join_contact hpd ⟨z,closure_mono he hz,hb hz'⟩ hpc

lemma Pattern.chain (L : Pattern μ) (ha : L.A.margin δ) (hb : L.B.margin δ) : Design μ δ (prepared δ (L.route 1 2)) := by
  refine (isPreconnected_Icc (a := (1:ℝ)) (b := 2)).induction₂'
    (fun s t => Design μ δ (prepared δ (L.route s t))) ?_
    (fun s t u _ _ _ => L.join s t u) (by simp) (by simp)
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have h1 : Tendsto (fun t : ℝ => t/x) (𝓝 x) (𝓝 1) := by
    simpa [ContinuousAt,Pi.div_def,div_self hx0.ne'] using (continuousAt_id (x := x)).div_const x
  have h2 : Tendsto (fun t : ℝ => x/t) (𝓝 x) (𝓝 1) := by
    simpa [ContinuousAt,Pi.div_def,div_self hx0.ne'] using
      (continuousAt_const (y := x)).div (continuousAt_id (x := x)) hx0.ne'
  filter_upwards [self_mem_nhdsWithin,(h1.eventually L.meet).filter_mono nhdsWithin_le_nhds,
    (h2.eventually L.meet).filter_mono nhdsWithin_le_nhds] with t ht h h'
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  exact ⟨L.short ha hb hx ht (by simpa only [div_mul_cancel₀ _ hx0.ne'] using h x),
    L.short ha hb ht hx (by simpa only [div_mul_cancel₀ _ ht0.ne'] using h' t)⟩

lemma Patch.inside (A : Patch μ) (hs : s ∈ Icc (1:ℝ) 2) (hx : x ∈ A.W)
    {z : ℂ} (hz : z ∈ closedBall 0 A.N) : (s:ℂ)*(x + A.b*z) ∈ band := by
  have h := A.safe x hx z hz
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  change 1/2 < ‖(s:ℂ)*(x + A.b*z)‖ ∧ ‖(s:ℂ)*(x + A.b*z)‖ < 2
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs0.le]
  constructor
  · linarith [mul_lt_mul_of_pos_left h.1 hs0,hs.1]
  · exact (mul_lt_of_lt_one_right hs0 h.2).trans_le hs.2


lemma Patch.place (A : Patch μ) (ha : A.margin δ) (hs : s ∈ Icc (1:ℝ) 2)
    (hx : x ∈ closedBall A.a δ)
    {f : Ω} (hf : f ∈ buriedRuns A.N A.Q) {S : Set ℂ}
    (h : MapsTo (fun z => (s:ℂ)*(x+A.b*z)) (T f 1) S) : prepared δ (A.piece s) S := by
  intro v hv
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  have hs' := Complex.ofReal_ne_zero.mpr hs0.ne'
  let y := x + v / (s:ℂ)
  have hy : y ∈ A.W := by
    apply ha
    apply mem_closedBall.mpr
    refine (dist_triangle _ x _).trans ?_
    rw [show dist y x = ‖v / (s:ℂ)‖ by rw [dist_eq_norm]; simp [y],norm_div,
      Complex.norm_real,Real.norm_of_nonneg hs0.le]
    linarith [mem_closedBall.mp hx,div_le_self (norm_nonneg v) hs.1]
  let e := ((Homeomorph.mulLeft₀ A.b A.hb).trans (Homeomorph.addLeft y)).trans
    (Homeomorph.mulLeft₀ (s:ℂ) hs')
  have he : MapsTo e (T f 1) ((fun z => v+z) '' S) := by
    intro z hz
    refine ⟨_,h hz,?_⟩
    change v+(s:ℂ)*(x+A.b*z) = (s:ℂ)*(x+v/(s:ℂ)+A.b*z)
    field_simp
    ring
  obtain ⟨ht,C,hc,hk,hq⟩ := hf
  exact ⟨e '' C,image_subset_iff.mpr (fun _ h' => map_buried e he (hc h')),y,hy,C,hq,hk,
    (hc.trans sdiff_subset).trans ht,rfl⟩

set_option maxHeartbeats 500000 in
lemma Patch.run (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (A : Patch (P.prod P)) (hδ : 0 < δ) (hmar : A.margin δ) (hs : s ∈ Icc (1:ℝ) 2)
    (hm : Monotone R) (hf : Feasible (P.prod P) R) :
    Feasible (P.prod P) (followed (prepared δ (A.piece s)) R) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  have hsc := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hε : closedBall A.a δ ⊆ A.W := (closedBall_subset_closedBall (by linarith : δ ≤ 2*δ)).trans hmar
  let g (p : ℂ × ℂ) := (s:ℂ)*(p.1 + A.b*p.2)
  let D := closedBall A.a δ ×ˢ closedBall (0:ℂ) A.N
  have hk : IsCompact (g '' D) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image (by unfold g; fun_prop)
  have hd : g '' D ⊆ band := by
    rintro _ ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
    exact A.inside hs (hε hx) hz
  obtain ⟨p,hp,hp'⟩ := uniform_compact hf hk hd
  have hstart : (s:ℂ)*A.a ∈ band := by
    simpa using A.inside hs (mem_of_mem_nhds A.hw) (mem_closedBall_self A.hN.le)
  apply propagate hB (followed_mono _ hm) hstart
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB (mul_ne_zero hsc A.hb)
  have ha : 0 < (P.prod P).real (buriedRuns A.N A.Q) :=
    ENNReal.toReal_pos A.pos.ne' (measure_ne_top _ _)
  refine ⟨_,mul_pos ha hp,?_⟩
  have hdiv : Tendsto (fun z : ℂ => z / (s:ℂ)) (𝓝 ((s:ℂ)*A.a)) (𝓝 A.a) := by
    simpa only [ContinuousAt,id_eq,mul_div_cancel_left₀ _ hsc] using
      (continuousAt_id (x := (s:ℂ)*A.a)).div_const (s:ℂ)
  filter_upwards [hdiv (closedBall_mem_nhds A.a hδ)] with w hw
  let x := w/(s:ℂ)
  have hxw : x ∈ closedBall A.a δ := hw
  have hxe : (s:ℂ)*x = w := mul_div_cancel₀ w hsc
  refine prefix_lower hB hm τ hφ hp.le ?_
  intro f hrun
  have heq (t : ℝ) (ht0 : 0 ≤ t) :
      w + X (φ f) (τ*t) = g (x, X f t) := by
    rw [hx f t ht0]
    unfold g
    dsimp only
    rw [mul_add,hxe,mul_assoc]
  have hin (t : ℝ) (hst : t ∈ Icc (0:ℝ) τ) : w + X (φ f) t ∈ g '' D := by
    have h0 := div_nonneg hst.1 ht.le
    have h1 : t/τ ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hst.2)
    have he' := heq (t/τ) h0
    rw [mul_div_cancel₀ _ ht.ne'] at he'
    exact ⟨(x,X f (t/τ)),⟨hxw,hrun.1 ⟨_,⟨h0,h1⟩,rfl⟩⟩,he'.symm⟩
  refine ⟨fun t hst => hd (hin t hst),?_,hp' _ (hin τ ⟨ht.le,le_rfl⟩)⟩
  intro S hS hR
  refine ⟨fun U hu => A.place hmar hs hxw hrun ?_,hR⟩
  rintro _ ⟨t,hst,rfl⟩
  exact hu (hS ⟨τ*t,⟨mul_nonneg ht.le hst.1,mul_le_of_le_one_right ht.le hst.2⟩,heq t hst.1⟩)
lemma carry_design (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {Q : Set ℂ → Prop} (hδ : 0 < δ) (plan : Design (P.prod P) δ Q) :
    ∀ R, Monotone R → Feasible (P.prod P) R → Feasible (P.prod P) (followed Q R) := by
  induction plan with
  | one A ha s hs => exact fun _ hm hf => Patch.run hB A hδ ha hs hm hf
  | combine _ _ h ih1 ih2 =>
    intro R hm hf
    apply (ih1 _ (followed_mono _ hm) (ih2 _ hm hf)).mono
    exact fun _ he => ⟨fun U hu => h _ (he.1 U hu) (he.2.1 U hu),he.2.2⟩

theorem execute_design (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (Q : Set ℂ → Prop) (hδ : 0 < δ) (h : Design (P.prod P) δ Q) : Feasible (P.prod P) Q :=
  (carry_design hB.toIsPreBrownianReal hδ h _ (fun _ _ _ _ => trivial)
    (feasible_empty hB)).mono fun S he => he.1 S Subset.rfl

def Pattern.link (L : Pattern μ) (δ r : ℝ) := prepared (δ*r) (L.route r (2*r))

lemma Pattern.margin (L : Pattern μ) : ∃ δ, 0 < δ ∧ L.A.margin δ ∧ L.B.margin δ := by
  obtain ⟨a,ha,ha'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp L.A.hw
  obtain ⟨b,hb,hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp L.B.hw
  refine ⟨min a b / 2, by positivity, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (by linarith [min_le_left a b] :
        2*(min a b / 2) ≤ a)).trans ha'
  · exact (closedBall_subset_closedBall (by linarith [min_le_right a b] :
        2*(min a b / 2) ≤ b)).trans hb'

lemma scale_patch {μ : Measure Ω} {A : Patch μ} {s : ℝ} {C : Set ℂ}
    (h : A.piece s C) (r : ℝ) :
    A.piece (s*r) ((fun z => (r:ℂ)*z) '' C) := by
  obtain ⟨x,hx,D,hq,hc,hb,rfl⟩ := h
  refine ⟨x,hx,D,hq,hc,hb,?_⟩
  rw [image_image,Complex.ofReal_mul]
  congr 1
  funext z
  ring


lemma scale_route (L : Pattern μ) {r : ℝ} (hr : 0 < r) {S U : Set ℂ}
    (h : prepared δ (L.route 1 2) S) (hs : MapsTo (fun z => (r:ℂ)*z) S U) :
    L.link δ r U := by
  have hk := Complex.ofReal_ne_zero.mpr hr.ne'
  intro v hv
  have hvr : ‖v / (r:ℂ)‖ ≤ δ := by
    rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
  obtain ⟨C,hc,hpc,⟨D,hd,hd'⟩,G,hg,hg'⟩ := h _ hvr
  let e := Homeomorph.mulLeft₀ (r:ℂ) hk
  have he : MapsTo e ((fun z => v / (r:ℂ) + z) '' S) ((fun z => v + z) '' U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hs hz,by change v + (r:ℂ)*z = (r:ℂ)*(v/(r:ℂ) + z); rw [mul_add,mul_div_cancel₀ _ hk]⟩
  refine ⟨e '' C,image_subset_iff.mpr (fun _ h' => map_buried e he (hc h')),
    hpc.image _ e.continuous.continuousOn,
    ⟨e '' D,image_mono hd,?_⟩,e '' G,image_mono hg,scale_patch hg' r⟩
  change L.A.piece r ((fun z => (r:ℂ)*z) '' D)
  simpa only [one_mul] using scale_patch hd' r

lemma route_trial {μ : Measure Ω} (L : Pattern μ) {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ)
    {f g : Ω} (hx : ∀ t, 0 ≤ t → X g (τ*t) = (r:ℂ)*X f t)
    {z : ℂ} (h : f ∈ trial (prepared δ (L.route 1 2)) 1 z) :
    g ∈ trial (L.link δ r) r ((r:ℂ)*z) := by
  obtain ⟨⟨t,ht',hs,he⟩,u,hu,hb,hm,hu'⟩ := h
  have eq (s : ℝ) (hs0 : 0 ≤ s) :
      ‖(r:ℂ)*z + X g (τ*s)‖ = r * ‖z + X f s‖ := by
    rw [hx s hs0,← mul_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have stay (s : ℝ) (hs0 : 0 ≤ s)
      (h1 : 1/2 < ‖z + X f s‖ ∧ ‖z + X f s‖ < 2*1) :
      r/2 < ‖(r:ℂ)*z + X g (τ*s)‖ ∧ ‖(r:ℂ)*z + X g (τ*s)‖ < 2*r := by
    rw [eq s hs0]
    constructor
    · linarith [mul_lt_mul_of_pos_left h1.1 hr]
    · linarith [mul_lt_mul_of_pos_left h1.2 hr]
  refine ⟨⟨τ*t,mul_pos ht ht',?_,?_⟩,τ*u,mul_nonneg ht.le hu,?_,?_,?_⟩
  · intro v hv
    have hv0 := div_nonneg hv.1 ht.le
    have hv1 : v/τ < t := (div_lt_iff₀ ht).mpr (by rw [mul_comm]; exact hv.2)
    simpa only [mul_div_cancel₀ _ ht.ne'] using stay _ hv0 (hs _ ⟨hv0,hv1⟩)
  · rw [eq t ht'.le,he]; ring
  · intro v hv
    have hv0 := div_nonneg hv.1 ht.le
    have hv1 : v/τ ≤ u := (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact hv.2)
    simpa only [mul_div_cancel₀ _ ht.ne'] using stay _ hv0 (hb _ ⟨hv0,hv1⟩)
  · apply scale_route L hr hm
    rintro _ ⟨s,hss,rfl⟩
    exact ⟨τ*s,⟨mul_nonneg ht.le hss.1,mul_le_mul_of_nonneg_left hss.2 ht.le⟩,by
      dsimp only
      rw [hx s hss.1,mul_add]⟩
  rw [eq u hu]
  exact lt_mul_of_one_lt_right hr hu'

theorem route_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (L : Pattern (P.prod P))
    (h : Feasible (P.prod P) (prepared δ (L.route 1 2))) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ r : ℝ, 0 < r → ∀ z : ℂ, ‖z‖ = r →
      p/2 ≤ (P.prod P).real (trial (L.link δ r) r z) := by
  have hs : sphere (0:ℂ) 1 ⊆ band := by
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    change 1/2 < ‖z‖ ∧ ‖z‖ < 2
    rw [hz]; norm_num
  obtain ⟨p,hp,hp'⟩ := uniform_compact h (isCompact_sphere _ _) hs
  refine ⟨min p 1,lt_min hp zero_lt_one,min_le_right _ _,?_⟩
  intro r hr z hz
  have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB hr'
  have hzm : z / (r:ℂ) ∈ sphere (0:ℂ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_div,hz,Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_self hr.ne']
  refine (show min p 1 / 2 ≤ p by linarith [min_le_left p (1:ℝ)]).trans
    ((hp' _ hzm).trans (image_probability hφ ?_))
  intro f hf
  simpa only [mul_div_cancel₀ _ hr'] using route_trial L hr ht (hx f) hf

theorem links_exist (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : 0 < (P.prod P) event) :
    ∃ L : Pattern (P.prod P), ∃ δ p : ℝ, 0 < δ ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ r : ℝ, 0 < r → ∀ z : ℂ, ‖z‖ = r →
      p/2 ≤ (P.prod P).real (trial (L.link δ r) r z) := by
  obtain ⟨D⟩ := clasp_exists hB he
  obtain ⟨L⟩ := pattern_exists D
  obtain ⟨δ,hδ,ha,hb⟩ := L.margin
  obtain ⟨p,hp,hp',hu⟩ := route_bound hB.toIsPreBrownianReal L
    (execute_design hB _ hδ (L.chain ha hb))
  exact ⟨L,δ,p,hδ,hp,hp',hu⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Weighted annular trials. The stopped-path comparison is adapted from the
Goldbach community modules FiniteContact.Tickets, Radial, Amplify and Comparison.
Only the event at the end of the comparison needs a measurable envelope.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FiniteContactAux AvoidanceRotationalTube AvoidanceAnnulusExit
noncomputable section

def sizeAt (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma size_pos (n : ℕ) : 0 < sizeAt n := by unfold sizeAt; positivity
lemma size_next (n : ℕ) : sizeAt (n+1) = sizeAt n / 2 := by
  rw [sizeAt,sizeAt,pow_succ]; ring
lemma size_strict : StrictAnti sizeAt :=
  strictAnti_nat_of_succ_lt fun n => by rw [size_next]; exact half_lt_self (size_pos n)

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p R r : ℝ} {z : ℂ} {M : Marks} {G : Finset ℕ → Prop} {D : Finset ℕ} {f g : Ω}
  {t : ℝ≥0} {a b k : ℕ}

/-- All requested marks except for an allowed set of losses must be collected
before the path exits the disk of radius R. -/
def collect (R : ℝ) (M : Marks) (G : Finset ℕ → Prop) (D : Finset ℕ) (z : ℂ) : Set Ω :=
  {f | ∃ t : ℝ, 0 ≤ t ∧ (∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < R) ∧
    ∃ J : Finset ℕ, G J ∧ ∀ i ∈ D, i ∉ J → M i (trace z f t)}

def capital (μ : Measure Ω) (R : ℝ) (M : Marks) (G : Finset ℕ → Prop) (D : Finset ℕ) (r : ℝ) :=
  sInf ((fun z => μ.real (collect R M G D z)) '' Metric.sphere (0:ℂ) r)

lemma cap_le (μ : Measure Ω) (R : ℝ) (M : Marks) (G : Finset ℕ → Prop)
    (D : Finset ℕ) (hz : ‖z‖ = r) :
    capital μ R M G D r ≤ μ.real (collect R M G D z) := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨_,_,rfl⟩; exact measureReal_nonneg⟩
  · exact ⟨z,by simpa only [Metric.mem_sphere,dist_zero_right] using hz,rfl⟩

omit [IsProbabilityMeasure μ] in
lemma le_cap {c : ℝ} (hr : 0 ≤ r)
    (h : ∀ w : ℂ, ‖w‖ = r → c ≤ μ.real (collect R M G D w)) :
    c ≤ capital μ R M G D r := by
  apply le_csInf
  · refine ⟨_,(r:ℂ),?_,rfl⟩
    simp [Complex.norm_real,abs_of_nonneg hr]
  · rintro _ ⟨w,hw,rfl⟩
    exact h _ (by simpa only [Metric.mem_sphere,dist_zero_right] using hw)

lemma cap_erase (hr : 0 ≤ r) (i : ℕ) :
    capital μ R M G D r ≤ capital μ R M G (D.erase i) r := by
  refine le_cap hr fun w hw => (cap_le μ R M G D hw).trans (measureReal_mono ?_)
  rintro g ⟨u,hu,hs,J,hj,h⟩
  exact ⟨u,hu,hs,J,hj,fun j hj' => h j (Finset.erase_subset _ _ hj')⟩

lemma paste_collect (hm : ∀ i, Monotone (M i))
    (hs : ∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < R)
    {D' : Finset ℕ} (hh : ∀ i ∈ D, i ∉ D' → M i (trace z f t))
    (hg : X g 0 = 0) (h : g ∈ collect R M G D' (z + X f t)) :
    paste t f g ∈ collect R M G D z := by
  obtain ⟨u,hu,hs',J,hj,hD'⟩ := h
  refine ⟨t+u,add_nonneg t.2 hu,?_,J,hj,?_⟩
  · intro s hst
    rcases lt_or_ge s t with hlt | hge
    · rw [X_paste_before hlt.le]
      exact hs s ⟨hst.1,hlt⟩
    · have heq : (t:ℝ) + (s-t) = s := by ring
      have h1 := X_paste_after (t := t) (sub_nonneg.mpr hge) f g hg
      rw [heq] at h1
      rw [h1,← add_assoc]
      exact hs' _ ⟨sub_nonneg.mpr hge, by linarith [hst.2]⟩
  · intro i hi hn
    by_cases hi' : i ∈ D'
    · exact hm i (suffix_trace hg) (hD' i hi' hn)
    exact hm i (prefix_trace (le_add_of_nonneg_right hu)) (hh i hi hi')

set_option maxHeartbeats 600000 in
lemma collect_section (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (hs : ∀ s ∈ Ico (0:ℝ) t, ‖z + X f s‖ < R)
    {D' : Finset ℕ} (hh : ∀ i ∈ D, i ∉ D' → M i (trace z f t))
    (hz : ‖z + X f t‖ = r) :
    capital (P.prod P) R M G D' r ≤
      (P.prod P).real {g | paste t f g ∈ collect R M G D z} :=
  (cap_le (P.prod P) R M G D' hz).trans
    (outer_mono (s := collect R M G D' (z + X f t))
      (t := {g | paste t f g ∈ collect R M G D z})
      ((ae_X_zero hB).mono fun _ hg h => paste_collect (f := f) (t := t) (z := z) (D := D) (D' := D') (G := G) hm hs hh hg h))

lemma inner_cap (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (D : Finset ℕ) (hz : ‖z‖ < r) (hr : r ≤ R) :
    capital (P.prod P) R M G D r ≤ (P.prod P).real (collect R M G D z) := by
  have h0 := (norm_nonneg z).trans hz.le
  have hl := first_law hB.toIsPreBrownianReal (rim_closed r) (reach hB hz)
  have hn : 0 ≤ capital (P.prod P) R M G D r := le_cap h0 fun _ _ => measureReal_nonneg
  rw [← one_mul (capital _ _ _ _ _ _), ← probReal_univ (μ := P.prod P)]
  refine outer_single hl _ _ hn ?_
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal,reach hB hz] with f hf hh
  intro _
  exact collect_section hB.toIsPreBrownianReal hm (t := first (rim r) z f) (f := f) (z := z)
    (D := D) (D' := D) (fun s hs => (before_rim hf hz s hs).trans_le hr)
    (fun _ hi h => (h hi).elim) (first_mem (rim_closed r) hh).2

lemma double_size (hk : 0 < k) : 2 * sizeAt k = sizeAt (k-1) := by
  have h := size_next (k-1)
  rw [Nat.sub_add_cancel hk] at h
  linarith

lemma cap_step (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (G : Finset ℕ → Prop) (D : Finset ℕ) (hk : a < k)
    (hb : k ≤ b) (hz : ‖z‖ = sizeAt k)
    (hp : p/2 ≤ (P.prod P).real (trial (M k) (sizeAt k) z)) :
    let w := capital (P.prod P) (sizeAt a) M G
    w D (sizeAt (min (k+1) b)) + (1-p)*w D (sizeAt (k-1)) +
      p*w (D.erase k) (sizeAt (k-1)) ≤
      2 * (P.prod P).real (collect (sizeAt a) M G D z) := by
  intro w
  have hr := size_pos k
  have he := double_size (show 0 < k by omega)
  have hr' : 2 * sizeAt k ≤ sizeAt a := he.le.trans (size_strict.antitone (by omega))
  have law := first_law hB.toIsPreBrownianReal (shell_closed _) (reach_shell hB hr hz)
  refine outer_half law _ _ _ (up_meas hr z) (up_half hB hr hz)
    (cap_erase (size_pos (k-1)).le k) hp ?_
  filter_upwards [ae_annulusHitOuter_or_inner hB (show sizeAt k/2 < ‖z‖ by linarith)
    (show ‖z‖ < 2*sizeAt k by linarith)] with f hf
  let u := first (shell (sizeAt k)) z f
  refine ⟨fun hu => ?_,fun hd => ?_,fun hm' => ⟨hm'.1,?_⟩⟩
  · have h := up_info hu
    exact collect_section hB.toIsPreBrownianReal hm (t := u) (z := z) (f := f) (D' := D) (D := D)
      (fun s hs => (h.1 s hs).trans_le hr') (fun _ hi h' => (h' hi).elim) (h.2.trans he)
  · have h := down_info (hf.resolve_left hd)
    have hh : ‖z + X f u‖ = sizeAt (k+1) := h.2.trans (size_next k).symm
    have hlow : w D (sizeAt (min (k+1) b)) ≤
        (P.prod P).real (collect (sizeAt a) M G D (z + X f u)) := by
      rcases lt_or_eq_of_le hb with hlt | rfl
      · rw [min_eq_left hlt]
        exact cap_le _ _ _ _ _ hh
      rw [min_eq_right (Nat.le_succ k)]
      exact inner_cap hB hm D (hh.trans_lt (size_strict (Nat.lt_succ_self k)))
        (size_strict.antitone hk.le)
    refine hlow.trans (outer_mono ?_)
    filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg
    intro hg'
    exact paste_collect (f := f) (t := u) (z := z) (D := D) (D' := D) hm
      (fun s hs => (h.1 s hs).trans_le hr') (fun _ hi h' => (h' hi).elim) hg hg'
  · have h := up_info hm'.1
    refine collect_section hB.toIsPreBrownianReal hm (t := u) (z := z) (f := f)
      (D' := D.erase k) (D := D) (fun s hs => (h.1 s hs).trans_le hr') ?_ (h.2.trans he)
    intro i hi he'
    have hik : i = k := by
      by_contra hh
      exact he' (Finset.mem_erase.mpr ⟨hh,hi⟩)
    subst i
    exact marked_of_stay (hm k) hm'.2 h.2 u.2


/-- Comparison for the reflected radial walk. At level k there is probability
p/2 of erasing k and stepping out, (1-p)/2 of stepping out without erasure,
and 1/2 of stepping in. The inner endpoint b reflects. -/
lemma comparison (hp : 0 < p) (hp' : p ≤ 1) (hab : a ≤ b)
    (w : Finset ℕ → ℕ → ℝ)
    (step : ∀ A ⊆ D, ∀ k, a < k → k ≤ b →
      w A (min (k+1) b) + (1-p) * w A (k-1) + p * w (A.erase k) (k-1) ≤ 2 * w A k)
    (last : ∀ A ⊆ D, 0 ≤ w A a) : 0 ≤ w D b := by
  classical
  let S := D.powerset ×ˢ Finset.Icc a b
  have mem (A : Finset ℕ) (k : ℕ) (hA : A ⊆ D) (hk : a ≤ k) (h' : k ≤ b) : (A,k) ∈ S :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hA,Finset.mem_Icc.mpr ⟨hk,h'⟩⟩
  obtain ⟨⟨B,j⟩,hb,hm⟩ := Finset.exists_min_image S (fun v => w v.1 v.2)
    ⟨_,mem D b (Finset.Subset.refl _) hab le_rfl⟩
  have low (A : Finset ℕ) (hA : A ⊆ D) (k : ℕ) (hk : a ≤ k) (h' : k ≤ b) :
      w B j ≤ w A k := hm _ (mem A k hA hk h')
  let T := S.filter (fun v => w v.1 v.2 = w B j)
  obtain ⟨⟨A,k⟩,ha,hmin⟩ := Finset.exists_min_image T Prod.snd
    ⟨(B,j),Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨hA,he⟩ := Finset.mem_filter.mp ha
  change w A k = w B j at he
  obtain ⟨hA,hk⟩ := Finset.mem_product.mp hA
  have hsub : A ⊆ D := Finset.mem_powerset.mp hA
  obtain ⟨hl,hr⟩ : a ≤ k ∧ k ≤ b := Finset.mem_Icc.mp hk
  refine le_trans ?_ (low D (Finset.Subset.refl _) b hab le_rfl)
  rcases eq_or_lt_of_le hl with rfl | hk'
  · rw [← he]
    exact last A hsub
  have hsub' : A.erase k ⊆ D := (Finset.erase_subset _ _).trans hsub
  have he' : w (A.erase k) (k-1) = w B j := by
    refine le_antisymm ?_ (low _ hsub' _ (by omega) (by omega))
    apply le_of_mul_le_mul_left _ hp
    have h1 := mul_le_mul_of_nonneg_left (low A hsub (k-1) (by omega) (by omega))
      (sub_nonneg.mpr hp')
    linarith only [h1,step A hsub k hk' hr,he,low A hsub (min (k+1) b) (by omega) (by omega)]
  have hle : k ≤ k-1 := hmin (A.erase k,k-1)
    (Finset.mem_filter.mpr ⟨mem _ _ hsub' (by omega) (by omega),he'⟩)
  omega

/-- The cost of losing level j, evaluated from the current level k.
The flat part applies when the path must first come back out through j. -/
def charge (p : ℝ) (w : ℕ → ℝ) (j k : ℕ) : ℝ := w j * (1 + p * ((j-k : ℕ) : ℝ))
def budget (p : ℝ) (w : ℕ → ℝ) (A : Finset ℕ) (k : ℕ) := ∑ j ∈ A, charge p w j k

lemma charge_nonneg {w : ℕ → ℝ} {j : ℕ} (hp : 0 ≤ p) (hw : 0 ≤ w j) (k : ℕ) :
    0 ≤ charge p w j k := by unfold charge; positivity

lemma charge_step {w : ℕ → ℝ} {j : ℕ} (hw : 0 ≤ w j)
    (hj : j ≤ b) (hk : 0 < k) :
    charge p w j (min (k+1) b) + (1-p)*charge p w j (k-1) +
      p * (if j ≠ k then charge p w j (k-1) else 0) ≤ 2 * charge p w j k := by
  unfold charge
  rcases lt_trichotomy j k with h|rfl|h
  · rw [ite_eq_left h.ne, Nat.sub_eq_zero_of_le (by omega : j ≤ min (k+1) b),
      Nat.sub_eq_zero_of_le (by omega : j ≤ k-1),Nat.sub_eq_zero_of_le h.le]
    push_cast
    exact le_of_eq (by ring)
  · rw [ite_eq_right (not_not.mpr rfl), Nat.sub_eq_zero_of_le (by omega : j ≤ min (j+1) b),
      Nat.sub_self,show j - (j-1) = 1 by omega]
    push_cast
    linarith only [mul_nonneg hw (sq_nonneg p)]
  · rw [ite_eq_left h.ne',min_eq_left (show k+1 ≤ b by omega), show j-(k-1) = (j-(k+1))+2 by omega,
      show j-k = (j-(k+1))+1 by omega]
    push_cast
    exact le_of_eq (by ring)

lemma budget_step {w : ℕ → ℝ} (hw : ∀ j ∈ D, 0 ≤ w j)
    (hd : ∀ j ∈ D, j ≤ b) (hk : 0 < k) :
    budget p w D (min (k+1) b) + (1-p)*budget p w D (k-1) +
      p*budget p w (D.erase k) (k-1) ≤ 2 * budget p w D k := by
  unfold budget
  rw [← Finset.filter_ne',Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj => charge_step (p := p) (hw j hj) (hd j hj) hk

theorem weighted (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hm : ∀ i, Monotone (M i)) (hp : 0 < p) (hp' : p ≤ 1)
    (ht : ∀ k, ∀ z : ℂ, ‖z‖ = sizeAt k →
      p/2 ≤ (P.prod P).real (trial (M k) (sizeAt k) z))
    {w : ℕ → ℝ} (hab : a ≤ b) (hd : ∀ j ∈ D, j ≤ b) (hw : ∀ j ∈ D, 0 ≤ w j) :
    1 - ∑ j ∈ D, w j ≤ (P.prod P).real
      (collect (sizeAt a) M (fun J => J ⊆ D ∧ budget p w J a < 1) D 0) := by
  let G (J : Finset ℕ) := J ⊆ D ∧ budget p w J a < 1
  let val (A : Finset ℕ) (k : ℕ) := capital (P.prod P) (sizeAt a) M G A (sizeAt k)
  have hstep : ∀ A ⊆ D, ∀ k, a < k → k ≤ b →
      val A (min (k+1) b) + (1-p)*val A (k-1) + p*val (A.erase k) (k-1) ≤ 2 * val A k := by
    intro A _ k hk hkb
    rw [mul_comm (2:ℝ),← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine le_cap (size_pos k).le fun z hz => ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ 2]
    exact cap_step hB hm G A hk hkb hz (ht _ _ hz)
  have hlow : 0 ≤ val D b + budget p w D b - 1 := by
    apply comparison (D := D) hp hp' hab (fun A k => val A k + budget p w A k - 1)
    · intro A hA k hk hb
      have hcost := budget_step (D := A) (w := w) (p := p) (fun j h => hw j (hA h))
        (fun j h => hd j (hA h)) (show 0 < k by omega)
      linarith only [hstep A hA k hk hb,hcost]
    intro A hA
    by_cases hl : budget p w A a < 1
    · have h1 : 1 ≤ val A a := by
        refine le_cap (size_pos a).le fun z _ => ?_
        have heq : collect (sizeAt a) M G A z = univ :=
          eq_univ_of_forall fun f => ⟨0,le_rfl,by simp,A,⟨hA,hl⟩,fun _ hi hn => (hn hi).elim⟩
        rw [heq,probReal_univ]
      have hn : 0 ≤ budget p w A a :=
        Finset.sum_nonneg fun j hj => charge_nonneg hp.le (hw j (hA hj)) _
      linarith
    have hn : 0 ≤ val A a := le_cap (size_pos a).le fun _ _ => measureReal_nonneg
    linarith
  have heq : budget p w D b = ∑ j ∈ D, w j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [charge,Nat.sub_eq_zero_of_le (hd j hj)]
  rw [heq] at hlow
  exact le_trans (by linarith only [hlow] : 1 - ∑ j ∈ D, w j ≤ val D b)
    (inner_cap hB hm D (by rw [norm_zero]; exact size_pos b) (size_strict.antitone hab))

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux


/-
SPDX-License-Identifier: Apache-2.0
Compact selection of countably many Brownian increments with prescribed
outer probability bounds. Uses Goldbach community FiniteContact.Outer.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FiniteContactAux AvoidanceRotationalTube
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P]

/-- The map records the already chosen increments. Its input is still
unrestricted until time t. -/
structure Stage (μ : Measure Ω) (K : Set Ω) (t q : ℝ) where
  run : Ω → Ω
  free : ∀ f s, s ≤ t → X (run f) s = X f s
  risk : μ.real {f | run f ∉ K} < 1 - q

def fits (a b : ℝ) (f g : Ω) :=
  ∀ s ∈ Icc (0:ℝ) (b-a), X f (a+s) = X f a + X g s

lemma fits_closed (a b : ℝ) (g : Ω) : IsClosed {f | fits a b f g} := by
  simp only [fits,ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_eq (by unfold X; fun_prop) (by unfold X; fun_prop)

lemma choose_step (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {K E : Set Ω} {a b q q' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hq : 0 ≤ q') (hq' : q' ≤ q) (hu : q' ≤ 1)
    (hE : 1 - (q-q') ≤ (P.prod P).real E)
    (U : Stage (P.prod P) K b q) :
    ∃ V : Stage (P.prod P) K a q', range V.run ⊆ range U.run ∧
      ∃ g ∈ E, ∀ f ∈ closure (range V.run), fits a b f g := by
  let t := a.toNNReal
  have ht : (t : ℝ) = a := Real.coe_toNNReal _ ha
  have hex : ∃ g ∈ E, X g 0 = 0 ∧
      (P.prod P).real {f | U.run (paste t f g) ∉ K} < 1 - q' := by
    by_contra! hn
    have h := outer_single ((paste_preserving hB t).comp Measure.measurePreserving_swap)
      {f | U.run f ∉ K} E (sub_nonneg.mpr hu)
      ((ae_X_zero hB).mono fun g hg hge => hn g hge hg)
    have hp := mul_le_mul_of_nonneg_right hE (sub_nonneg.mpr hu)
    linarith only [h,hp,U.risk,mul_nonneg (sub_nonneg.mpr hq') hq]
  obtain ⟨g,hg,hz,hr⟩ := hex
  let V : Stage (P.prod P) K a q' := ⟨fun f => U.run (paste t f g), by
    intro f s hs
    rw [U.free _ _ (hs.trans hab),X_paste_before (by rwa [ht] : s ≤ (t:ℝ))], hr⟩
  refine ⟨V,?_,g,hg,?_⟩
  · rintro _ ⟨f,rfl⟩
    exact ⟨paste t f g,rfl⟩
  have hsub : range V.run ⊆ {f | fits a b f g} := by
    rintro _ ⟨f,rfl⟩ s hs
    change X (U.run (paste t f g)) (a+s) = X (U.run (paste t f g)) a + X g s
    rw [U.free _ _ (by linarith [hs.2]),U.free _ _ hab,← ht,
      X_paste_after hs.1 _ _ hz, X_paste_before le_rfl]
  exact fun _ hf => closure_minimal hsub (fits_closed a b g) hf

theorem choose_all (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t q : ℕ → ℝ} {E : ℕ → Set Ω} {K : Set Ω} (hc : IsCompact K)
    (hm : q 0 < (P.prod P).real K)
    (ht : ∀ n, 0 ≤ t (n+1) ∧ t (n+1) ≤ t n)
    (hq : ∀ n, 0 ≤ q (n+1) ∧ q (n+1) ≤ q n ∧ q (n+1) ≤ 1)
    (hE : ∀ n, 1 - (q n - q (n+1)) ≤ (P.prod P).real (E n)) :
    ∃ f ∈ K, ∀ n, ∃ g ∈ E n, fits (t (n+1)) (t n) f g := by
  let S (n : ℕ) := Stage (P.prod P) K (t n) (q n)
  let init : S 0 := ⟨id,fun _ _ _ => rfl, by
    change (P.prod P).real Kᶜ < _
    rw [probReal_compl_eq_one_sub hc.isClosed.measurableSet]
    exact sub_lt_sub_left hm _⟩
  have step (n : ℕ) (U : S n) :
      ∃ V : S (n+1), range V.run ⊆ range U.run ∧
        ∃ g ∈ E n, ∀ f ∈ closure (range V.run), fits (t (n+1)) (t n) f g :=
    choose_step hB (ht n).1 (ht n).2 (hq n).1 (hq n).2.1 (hq n).2.2 (hE n) U
  let V (n : ℕ) : S n := Nat.rec (motive := S) init (fun i u => (step i u).choose) n
  have hv (n : ℕ) : range (V (n+1)).run ⊆ range (V n).run ∧
      ∃ g ∈ E n, ∀ f ∈ closure (range (V (n+1)).run), fits (t (n+1)) (t n) f g :=
    (step n (V n)).choose_spec
  let C (n : ℕ) := K ∩ closure (range (V n).run)
  have hn (n : ℕ) : (C n).Nonempty := by
    by_contra hno
    have he : {f | (V n).run f ∉ K} = univ :=
      eq_univ_of_forall fun f hf => hno ⟨_,hf,subset_closure (mem_range_self f)⟩
    have hr := (V n).risk
    rw [he,probReal_univ] at hr
    linarith [(hq n).1,(hq n).2.1]
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => inter_subset_inter Subset.rfl (closure_mono (hv n).1)) hn
    (hc.inter_right isClosed_closure) (fun _ => hc.isClosed.inter isClosed_closure)
  refine ⟨f,(mem_iInter.mp hf 0).1,fun n => ?_⟩
  obtain ⟨g,hg,hg'⟩ := (hv n).2
  exact ⟨g,hg,hg' f (mem_iInter.mp hf (n+1)).2⟩

/-- The sets of admissible increments need not be measurable. The compact
set is chosen inside the prescribed full event, and each step retains actual
increments by closed equalities before taking the intersection. -/
theorem select_increments (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {t : ℕ → ℝ} {E : ℕ → Set Ω} {C : ℝ} (hC : 0 < C)
    (ht : ∀ᶠ n in atTop, 0 ≤ t (n+1) ∧ t (n+1) ≤ t n)
    (hE : ∀ᶠ n in atTop, 1 - C * sizeAt n ≤ (P.prod P).real (E n))
    {A : Ω → Prop} (hA : ∀ᵐ f ∂P.prod P, A f) :
    ∃ f, A f ∧ ∀ᶠ n in atTop, ∃ g ∈ E n, fits (t (n+1)) (t n) f g := by
  obtain ⟨N,hs,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hA)
  have hp : 0 < (P.prod P) Nᶜ := by rw [(prob_compl_eq_one_iff hm).mpr hz]; exact zero_lt_one
  obtain ⟨K,hk,hc,hp'⟩ :=
    hm.compl.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hp
  have hpos := ENNReal.toReal_pos hp'.ne' (measure_ne_top _ _)
  let q (n : ℕ) := 2*C * sizeAt n
  have hlim : Tendsto q atTop (𝓝 0) := by
    have hh : Tendsto sizeAt atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hh.const_mul (2*C)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.and (hE.and (hlim.eventually (gt_mem_nhds hpos))))
  have hq (i : ℕ) : q (i+1) = q i / 2 := by unfold q; rw [size_next]; ring
  have hqp (i : ℕ) : 0 < q i := mul_pos (by positivity) (size_pos _)
  have hq' (i : ℕ) : 0 ≤ q (n+i+1) ∧ q (n+i+1) ≤ q (n+i) ∧ q (n+i+1) ≤ 1 := by
    have he : q (n+i) < (P.prod P).real K := (hn _ (Nat.le_add_right n i)).2.2
    rw [hq]
    constructor
    · exact (half_pos (hqp _)).le
    exact ⟨(half_lt_self (hqp _)).le,(half_lt_self (hqp _)).le.trans (he.le.trans measureReal_le_one)⟩
  obtain ⟨f,hf,hf'⟩ := choose_all hB (t := fun i => t (n+i)) (q := fun i => q (n+i))
    (E := fun i => E (n+i)) hc (hn n le_rfl).2.2 (fun i => (hn _ (Nat.le_add_right n i)).1) hq'
    (by
      intro i
      change 1 - (q (n+i) - q (n+i+1)) ≤ _
      rw [hq, show q (n+i) - q (n+i) / 2 = C * sizeAt (n+i) by unfold q; ring]
      exact (hn _ (Nat.le_add_right n i)).2.1)
  refine ⟨f,Classical.byContradiction fun h => hk hf (hs h),eventually_atTop.mpr ⟨n,?_⟩⟩
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact hf' i

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux


/-
SPDX-License-Identifier: Apache-2.0
Two staggered families of intervals. Each must fill its central band because
the other family changes increments there. In the remaining bands the second
family only needs to pay for the exceptional levels missed by the first.
-/

open Set Filter MeasureTheory
open scoped Classical
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
noncomputable section

def outside (m : ℕ) := m^4 + m + 1
def broad (m : ℕ) := Finset.Icc (m^4 + 2*m^3) (256*m^4 - 16*m)
def central (m : ℕ) := Finset.Icc (16*m^4 - 16*m^3) (16*m^4 + 16*m^3)
def wanted (m : ℕ) (N : Set ℕ) := (broad m).filter (fun j => j ∈ N ∧ j ∉ central m)
def request (m : ℕ) (N : Set ℕ) := central m ∪ wanted m N
def feasible (m : ℕ) (N : Set ℕ) (H : ℕ) :=
  0 < H ∧ (wanted m N).card ≤ 256*m^2*H
def covers (m : ℕ) (N : Set ℕ) (H : ℕ) (M : Set ℕ) :=
  (∀ j ∈ central m, j ∉ M) ∧ ((broad m).filter (fun j => j ∈ N ∩ M)).card < H

variable {m j H : ℕ} {N M : Set ℕ} {p : ℝ}

lemma powers (hm : 2 ≤ m) : m+1 ≤ m^3 ∧ 2*m^3 ≤ m^4 := by
  have h : m^2 ≤ m^3 := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · nlinarith
  rw [show m^4 = m*m^3 by ring]
  exact Nat.mul_le_mul_right _ hm

lemma central_sub (hm : 2 ≤ m) : central m ⊆ broad m := by
  intro i hi
  obtain ⟨h,h'⟩ := powers hm
  simp only [central,broad,Finset.mem_Icc] at hi ⊢
  omega

lemma requested (hm : 2 ≤ m) : request m N ⊆ broad m := by
  intro i hi
  rcases Finset.mem_union.mp hi with h|h
  · exact central_sub hm h
  exact (Finset.mem_filter.mp h).1

lemma distances (hm : 2 ≤ m) (hj : j ∈ broad m) :
    m^3 ≤ j - outside m ∧ j + 16*m ≤ (4*m)^4 := by
  have ⟨h,h'⟩ := powers hm
  simp only [broad,Finset.mem_Icc] at hj
  unfold outside
  norm_num [mul_pow]
  omega

lemma central_depth (hm : 2 ≤ m) (hj : j ∈ central m) :
    m^4 ≤ j - outside m := by
  have ⟨h,h'⟩ := powers hm
  simp only [central,Finset.mem_Icc] at hj
  unfold outside
  omega

lemma first_feasible (hm : 2 ≤ m) : feasible m univ (m^2) := by
  have sub (U : Set ℕ) : wanted m U ⊆ broad m := Finset.filter_subset _ _
  refine ⟨by positivity, (Finset.card_le_card (sub univ)).trans ?_⟩
  rw [broad,Nat.card_Icc,show 256*m^2*m^2 = 256*m^4 by ring]
  have := powers hm
  omega

lemma second_feasible (hm : 2 ≤ m) (h : covers m univ (m^2) M)
    (h' : covers (4*m) univ ((4*m)^2) M) : feasible (2*m) M 1 := by
  let B (n : ℕ) (U : Set ℕ) := (broad n).filter (fun j => j ∈ U ∩ M)
  let A (n : ℕ) := B n univ
  have inc (n : ℕ) (U : Set ℕ) (i : ℕ) (h1 : i ∈ broad n) (h2 : i ∈ U) (h3 : i ∈ M) :
      i ∈ B n U := Finset.mem_filter.mpr ⟨h1,h2,h3⟩
  have hs : wanted (2*m) M ⊆ A m ∪ A (4*m) := by
    intro i hi
    obtain ⟨hb,hM,hc⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_union.mpr
    have ⟨h1,h2⟩ := powers hm
    suffices i ∈ broad m ∨ i ∈ broad (4*m) from
      this.imp (fun h₁ => inc _ univ i h₁ (mem_univ _) hM)
        (fun h₁ => inc _ univ i h₁ (mem_univ _) hM)
    norm_num [broad,central,mul_pow] at hb hc ⊢
    omega
  refine ⟨by decide,(Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)⟩
  have h1 : (A m).card < m^2 := h.2
  have h2 : (A (4*m)).card < (4*m)^2 := h'.2
  norm_num [mul_pow] at h2 ⊢
  omega

lemma interval_filled (hm : 2 ≤ m) (h : covers m univ (m^2) M)
    (h' : covers (4*m) univ ((4*m)^2) M) (g : covers (2*m) M 1 N)
    (hj : 16*m^4 ≤ j) (hj' : j < 16*(4*m)^4) : j ∉ M ∩ N := by
  rintro ⟨hmj,hnj⟩
  have ha : j ∉ central m := fun e => h.1 _ e hmj
  have hb : j ∉ central (4*m) := fun e => h'.1 _ e hmj
  have hc : j ∉ broad (2*m) := by
    intro he
    have hh := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ g.2)
    have ho := Finset.card_eq_zero.mp hh
    have hi : j ∈ (broad (2*m)).filter (fun i => i ∈ M ∩ N) :=
      Finset.mem_filter.mpr ⟨he,hmj,hnj⟩
    rw [ho] at hi
    exact Finset.notMem_empty _ hi
  have ⟨h1,h2⟩ := powers hm
  norm_num [broad,central,mul_pow] at ha hb hc hj'
  omega

lemma all_filled (h : ∀ᶠ i : ℕ in atTop, covers (4^i) univ ((4^i)^2) M)
    (g : ∀ᶠ i : ℕ in atTop, covers (2*4^i) M 1 N) :
    ∀ᶠ j : ℕ in atTop, j ∉ M ∩ N := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.and g)
  filter_upwards [eventually_ge_atTop (16*256^(k+1))] with j hj
  have hpow : 256^(k+1) ≤ j / 16 := Nat.le_div_iff_mul_le (by decide) |>.mpr
    (by rwa [mul_comm])
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near (le_trans (Nat.one_le_pow _ _ (by decide)) hpow)
    (by decide : 1 < (256:ℕ))
  have hki : k+1 ≤ i := by
    by_contra! hn
    exact hi'.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans hpow)
  have hm : 2 ≤ 4^i := (show 2 ≤ 4^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hnext := (hk (i+1) (by omega)).1
  rw [pow_succ'] at hnext
  apply interval_filled hm (hk i (by omega)).1 hnext (hk i (by omega)).2
  · rw [pow_right_comm,show (4:ℕ)^4 = 256 by decide,mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp hi
  · rw [← pow_succ',pow_right_comm,show (4:ℕ)^4 = 256 by decide,mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mp hi'

def fee (p : ℝ) (m H j : ℕ) :=
  if j ∈ central m then 1/(p*(m:ℝ)^4) else 1/(p*(m:ℝ)^3*H)

lemma fee_nonneg (hp : 0 < p) (m H j : ℕ) : 0 ≤ fee p m H j := by
  unfold fee
  split <;> positivity

lemma sum_fee (hm : 2 ≤ m) (hp : 0 < p) (h : feasible m N H) :
    ∑ j ∈ request m N, fee p m H j ≤ 289/(p*m) := by
  have hcen : (central m).card ≤ 33*m^3 := by
    rw [central,Nat.card_Icc]
    have := powers hm
    omega
  have hd : Disjoint (central m) (wanted m N) :=
    Finset.disjoint_left.mpr fun _ hc hw => (Finset.mem_filter.mp hw).2.2 hc
  have h1 : ∑ j ∈ central m, fee p m H j = (central m).card * (1/(p*(m:ℝ)^4)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hj => ite_eq_left hj
  have h2 : ∑ j ∈ wanted m N, fee p m H j =
      (wanted m N).card * (1/(p*(m:ℝ)^3*H)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ hj => ite_eq_right (Finset.mem_filter.mp hj).2.2
  have hH := h.1
  have hm0 : 0 < m := by omega
  rw [request, Finset.sum_union hd,h1,h2]
  calc
    _ ≤ (33*(m:ℝ)^3)*(1/(p*m^4)) + (256*(m:ℝ)^2*H)*(1/(p*m^3*H)) := by
      have hcard := h.2
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hcen) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
    _ = _ := by field_simp; ring

lemma charge_bounds (hm : 2 ≤ m) (hp : 0 < p) (hH : 0 < H) (hj : j ∈ broad m) :
    1/(H:ℝ) ≤ charge p (fee p m H) j (outside m) ∧
    (j ∈ central m → 1 ≤ charge p (fee p m H) j (outside m)) := by
  have hm0 : 0 < m := by omega
  unfold charge fee
  split
  · next hc =>
    have hd : (m:ℝ)^4 ≤ ((j-outside m : ℕ) : ℝ) := by exact_mod_cast central_depth hm hc
    have he : (1:ℝ) ≤ 1/(p*m^4)*(1+p*((j-outside m : ℕ) : ℝ)) := by
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hd hp.le]
    exact ⟨(div_le_self zero_le_one (by exact_mod_cast hH : (1:ℝ) ≤ H)).trans he,fun _ => he⟩
  · next hc =>
    have hd : (m:ℝ)^3 ≤ ((j-outside m : ℕ) : ℝ) := by exact_mod_cast (distances hm hj).1
    refine ⟨?_,fun h => (hc h).elim⟩
    rw [one_div,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    rw [← mul_assoc, mul_comm (H:ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity : (H:ℝ) ≠ 0)]
    linarith [mul_le_mul_of_nonneg_left hd hp.le]

lemma coverage (hm : 2 ≤ m) (hp : 0 < p) (hH : 0 < H) {J : Finset ℕ}
    (hs : J ⊆ request m N) (hb : budget p (fee p m H) J (outside m) < 1)
    (hw : ∀ j ∈ request m N, j ∉ J → j ∉ M) : covers m N H M := by
  have hc (i) (hi : i ∈ J) := charge_bounds hm hp hH (requested hm (hs hi))
  have hno (i) (hi : i ∈ central m) : i ∉ M := by
    apply hw _ (Finset.mem_union_left _ hi)
    intro he
    exact hb.not_ge (((hc _ he).2 hi).trans (Finset.single_le_sum
      (f := fun j => charge p (fee p m H) j (outside m))
      (fun _ _ => charge_nonneg hp.le (fee_nonneg hp _ _ _) _) he))
  refine ⟨hno,lt_of_le_of_lt (Finset.card_le_card (t := J) ?_) ?_⟩
  · intro i hi
    obtain ⟨hi,hN,hM⟩ := Finset.mem_filter.mp hi
    exact Classical.byContradiction fun hn => hw i (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hi,hN,fun e => hno _ e hM⟩)) hn hM
  have ht : ∑ _i ∈ J, 1/(H:ℝ) < 1 :=
    (Finset.sum_le_sum fun i hi => (hc i hi).1).trans_lt hb
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_one (by positivity)] at ht
  exact_mod_cast ht

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end

section
/-
SPDX-License-Identifier: Apache-2.0
Dyadic bounds on the initial offset and the time needed to exit the outer
circle. Uses the Goldbach community Clock and FiniteContact modules.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ApproachRootAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {δ p : ℝ} {m j H : ℕ} {N : Set ℕ}

def stamp (m : ℕ) := sizeAt (m^4) ^ 2

lemma stamp_pos (m : ℕ) : 0 < stamp m := sq_pos_of_pos (size_pos _)
lemma stamp_le (m : ℕ) : stamp m ≤ 1 :=
  pow_le_one₀ (size_pos _).le (ClockAux.dy_le _)

lemma stamp_gap (hm : 2 ≤ m) : stamp m / 4 ≤ stamp m - stamp (4*m) := by
  have hp : 0 < m^4 := by positivity
  have hn : m^4 + 1 ≤ (4*m)^4 := by norm_num [mul_pow]; omega
  have h := pow_le_pow_left₀ (size_pos _).le (size_strict.antitone hn) 2
  rw [size_next] at h
  unfold stamp
  linarith [sq_nonneg (sizeAt (m^4))]

lemma size_add (a b : ℕ) : sizeAt (a+b) = sizeAt a * sizeAt b := pow_add _ _ _

lemma slow (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    (P.prod P).real {f | ‖X f (stamp m / 4)‖ ≤ sizeAt (outside m)} ≤ sizeAt m := by
  let r := sizeAt m
  let R := sizeAt (outside m)
  have hr : 0 < r := size_pos _
  have hR : 0 < R := size_pos _
  have he : R = sizeAt (m^4) * r / 2 := by unfold R outside; rw [size_next,size_add]
  have ht : r⁻¹ ^ 4 * (R*r)^2 = stamp m / 4 := by rw [he,stamp]; field_simp; ring
  have h := ClockFoundation.gaussian_disk hB (mul_pos hR hr) (inv_pos.mpr hr)
  rw [ht,show r⁻¹*(R*r) = R by field_simp] at h
  refine h.trans ?_
  change 1 / (2*r⁻¹^2) ≤ r
  have hle : r ≤ 1 := ClockAux.dy_le m
  field_simp
  linarith

lemma small_start (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (hδ : 0 < δ) :
    ∀ᵐ f ∂P.prod P, ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, j + 4*m ≤ m^4 →
      ‖X f (stamp m)‖ ≤ δ * sizeAt j := by
  let c (m : ℕ) : ℝ≥0 := ⟨stamp m,(stamp_pos m).le⟩
  let E (m : ℕ) := scaleMap2 (c m) ⁻¹' ClockAux.large (sizeAt m)
  let C := 2*(ClockAux.fourth P * 256^4)
  have hC : 0 ≤ C := by unfold C ClockAux.fourth; positivity
  have he (m) : (P.prod P) (E m) ≤ ENNReal.ofReal (C*(ClockAux.dy m)^4) := by
    have hp := size_pos m
    have hl : 0 < (c m : ℝ) := stamp_pos _
    have law := measurePreserving_scaleMap2 hB (NNReal.coe_pos.mp hl).ne'
    refine (law.measure_preimage_le _).trans ((ClockAux.large_bound hB hp).trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le (ClockAux.dy_le m) (by decide : 4 ≤ 12)) hC)
  have hev := ae_eventually_notMem (s := E) ((tsum_le_tsum he).trans_lt (ClockAux.dy_sum hC)).ne
  filter_upwards [hev] with f hf
  filter_upwards [hf,ClockAux.dy_tends.eventually (gt_mem_nhds hδ)] with m hm hs j hj
  have hb : ‖X (scaleMap2 (c m) f) 1‖ ≤ 1/(128*sizeAt m^3) :=
    le_of_not_gt fun h => hm ⟨1,one_mem_I_unit,h⟩
  have hp := size_pos m
  have heq : Real.sqrt (c m : ℝ) = sizeAt (m^4) := Real.sqrt_sq (size_pos _).le
  rw [X_scaleMap2 _ _ zero_le_one,mul_one,norm_mul,norm_inv,Complex.norm_real,heq,
    Real.norm_of_nonneg (size_pos _).le,inv_mul_le_iff₀ (size_pos _)] at hb
  have hle := size_strict.antitone hj
  rw [size_add,show sizeAt (4*m) = sizeAt m ^ 4 by rw [mul_comm]; exact pow_mul _ _ _] at hle
  refine hb.trans ((mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1/(128*sizeAt m^3))).trans ?_)
  change sizeAt m < δ at hs
  have hk := size_pos j
  calc
    _ = sizeAt m / 128 * sizeAt j := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hk.le

def Pattern.missed (L : Pattern μ) (f : Ω) :=
  {j : ℕ | ¬ ∃ C ⊆ KSet (T f 1), L.route (sizeAt j) (2 * sizeAt j) C}

def Pattern.ready (L : Pattern μ) (δ p : ℝ) (m : ℕ) (N : Set ℕ) (H : ℕ) : Set Ω :=
  {g | ∃ J : Finset ℕ, (J ⊆ request m N ∧ budget p (fee p m H) J (outside m) < 1) ∧
    ∀ j ∈ request m N, j ∉ J →
      L.link δ (sizeAt j) (T g (stamp m - stamp (4*m)))}

def Pattern.chance (L : Pattern μ) (δ p : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ z : ℂ, ‖z‖ = r → p/2 ≤ μ.real (trial (L.link δ r) r z)

lemma ready_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {L : Pattern (P.prod P)} (hp : 0 < p) (hp' : p ≤ 1) (ht : L.chance δ p)
    (hm : 2 ≤ m) (hF : feasible m N H) :
    1 - (289/(p*m) + sizeAt m) ≤ (P.prod P).real (L.ready δ p m N H) := by
  let M := fun k => L.link δ (sizeAt k)
  have hM (k : ℕ) : Monotone (M k) := prepared_mono _ _
  have hd (i : ℕ) (hi : i ∈ request m N) : i ≤ (4*m)^4 :=
    (Nat.le_add_right i _).trans (distances hm (requested hm hi)).2
  have hab : outside m ≤ (4*m)^4 := by
    obtain ⟨h₁,h₂⟩ := powers hm
    unfold outside
    norm_num [mul_pow]
    omega
  let G (J : Finset ℕ) := J ⊆ request m N ∧ budget p (fee p m H) J (outside m) < 1
  let E := collect (sizeAt (outside m)) M G (request m N) 0
  let S := {g | ‖X g (stamp m / 4)‖ ≤ sizeAt (outside m)}
  have hlow : 1 - 289/(p*m) ≤ (P.prod P).real E :=
    (sub_le_sub_left (sum_fee hm hp hF) _).trans
      (weighted hB hM hp hp' (fun k => ht _ (size_pos k)) hab hd
        (fun j _ => fee_nonneg hp m H j))
  have hsub : E ⊆ L.ready δ p m N H ∪ S := by
    rintro g ⟨u,_,hs,J,hg,hj⟩
    rcases le_or_gt u (stamp m / 4) with h | h
    · left
      refine ⟨J,hg,fun j hi hn => hM j ?_ (hj j hi hn)⟩
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,⟨hv.1,hv.2.trans (h.trans (stamp_gap hm))⟩,by simp⟩
    right
    have hh := hs _ ⟨(by have := stamp_pos m; positivity),h⟩
    rw [zero_add] at hh
    exact hh.le
  have hle := (measureReal_mono (μ := P.prod P) hsub).trans (measureReal_union_le _ _)
  have hS : (P.prod P).real S ≤ sizeAt m := slow hB.toIsPreBrownianReal m
  linarith only [hlow,hle,hS]

lemma fits_covers {L : Pattern μ} (hp : 0 < p) (hm : 2 ≤ m) (hH : 0 < H)
    {f g : Ω} (hf : ∀ j : ℕ, j + 4*(4*m) ≤ (4*m)^4 → ‖X f (stamp (4*m))‖ ≤ δ * sizeAt j)
    (hg : g ∈ L.ready δ p m N H) (he : fits (stamp (4*m)) (stamp m) f g) :
    covers m N H (L.missed f) := by
  obtain ⟨J,⟨hs,hb⟩,hj⟩ := hg
  apply coverage hm hp hH hs hb
  intro j hi hn hno
  have hd := (distances hm (requested hm hi)).2
  obtain ⟨C,hc,hr⟩ := hj j hi hn _ (hf j (by omega))
  apply hno
  refine ⟨C,hc.trans (SpliceAux.K_mono ?_),hr⟩
  rintro _ ⟨_,⟨s,hs',rfl⟩,rfl⟩
  exact ⟨stamp (4*m)+s,⟨add_nonneg (stamp_pos _).le hs'.1,
    by linarith [hs'.2,stamp_le m]⟩,he _ hs'⟩

end
end Conjectures.BrownianBuriedPoints.ApproachRootAux
end
