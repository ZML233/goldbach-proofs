import Conjectures.BrownianBuriedPoints.RootDichotomy.Links

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach community FiniteContact constructions. A positive
margin at each end lets us translate a whole annular crossing after sampling it.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.RootAux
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
end Conjectures.BrownianBuriedPoints.RootAux
