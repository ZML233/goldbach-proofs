import Conjectures.BrownianBuriedPoints.RootDichotomy.Midpoint
import Conjectures.BrownianBuriedPoints.FiniteContact.Perform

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
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
