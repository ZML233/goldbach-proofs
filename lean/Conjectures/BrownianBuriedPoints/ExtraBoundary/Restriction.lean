import Conjectures.BrownianBuriedPoints.ExtraBoundary.Diagrams
import Conjectures.BrownianBuriedPoints.Landing.HarmonicLaw
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Power

-- SPDX-License-Identifier: Apache-2.0

section
/-! Closure of the saturation condition in the conformal limit. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι α : Type} [Fintype α] {u : Ultrafilter ι} {B r : ℝ} {D : ι → Diagram α B}

namespace Sample
variable (s : Sample u D r) {J : Finset α}

omit [Fintype α] in
lemma inside (J : Finset α) :
    joint s.G J ⊆ stable u (fun i => joint (D i).A J) := by
  apply stable_cell (U := fun i => ambient (D i).A J) isPreconnected_connectedComponentIn
    (joint_zero (fun K => (s.limit K).center) J)
  intro z hz
  have hs := joint_inside s.G J hz
  exact stable_ambient hs.1 fun j hj => (s.limit {j}).contains (hs.2 j hj)

omit [Fintype α] in
lemma cap_pass {x : ℂ} (hx : x ∈ closure (joint s.G J))
    (h : ∀ j ∈ J, CommonCap u (fun i => ((D i).A {j}).U) x) :
    CommonCap u (fun i => joint (D i).A J) x := by
  exact (CommonCap.joint (C := fun i => (D i).A) h).attach
    (joint_disk s.G J) (s.inside J) hx

omit [Fintype α] in
lemma gate_pass {x : ℂ} (hx : x ∈ circ) (hh : x ∈ closure (joint s.G J))
    (hc : CommonCap u (fun i => joint (D i).A J) x)
    (hs : joint s.G J ⊆ (s.G J).U)
    (h : ∀ᶠ i in (u : Filter ι), joint (D i).A J ⊆ ((D i).A J).U) :
    Gate u (fun i => (D i).A J) (s.G J) x :=
  ⟨(s.limit J).is_site hx (hc.mono h) (closure_mono hs hh),hc.mono h⟩

lemma sat : Saturated s.G s.T s.Y s.V := by
  intro J hen ht
  have marked (j : α) (hj : j ∈ J) := (s.recover (hen j hj)).1
  have h1 := s.cap_pass ht.1 (fun j hj => (marked j hj).first.cap)
  have h2 := s.cap_pass ht.2.1 (fun j hj => (marked j hj).second.cap)
  have h3 := s.cap_pass ht.2.2 (fun j hj => (marked j hj).third.cap)
  have hm {x : ℂ} {v : ι → ℂ} (hv : Tendsto v u (𝓝 x)) (hc : ∀ i, v i ∈ circ)
      (h : CommonCap u (fun i => joint (D i).A J) x) :
      ∀ᶠ i in (u : Filter ι), v i ∈ closure (joint (D i).A J) := by
    obtain ⟨ρ,hρ,hh⟩ := h
    filter_upwards [hh,hv.eventually (ball_mem_nhds x hρ)] with i hi hj
    exact closure_mono hi (isOpen_ball.inter_closure ⟨hj,circ_closure (hc i)⟩)
  have he : ∀ᶠ i in (u : Filter ι), enabled (D i).T J :=
    (eventually_all_finset J).mpr fun j hj => s.active (hen j hj)
  have hs : ∀ᶠ i in (u : Filter ι), J ∈ (D i).T ∧ joint (D i).A J ⊆ ((D i).A J).U := by
    filter_upwards [he,hm tendsto_const_nhds (fun _ => one_circ) h1,
      hm (point_cont.continuousAt.tendsto.comp s.y) (fun i => point_mem (D i).Y) h2,
      hm (point_cont.continuousAt.tendsto.comp s.v) (fun i => point_mem (D i).V) h3]
      with i hi hu hv hw using (D i).sat J hi ⟨hu,hv,hw⟩
  have hsub := hs.mono fun _ hi => hi.2
  have hg : joint s.G J ⊆ (s.G J).U :=
    (s.limit J).encloses isPreconnected_connectedComponentIn
      (joint_zero (fun K => (s.limit K).center) J) ((s.inside J).trans (stable_mono hsub))
  exact ⟨s.retain (hs.mono fun _ hi => hi.1)
    ⟨s.gate_pass one_circ ht.1 h1 hg hsub,s.gate_pass (point_mem s.Y) ht.2.1 h2 hg hsub,
      s.gate_pass (point_mem s.V) ht.2.2 h3 hg hsub⟩,hg⟩

omit [Fintype α] in
lemma bound (J : Finset α) : (s.G J).innerRadius ≤ B :=
  (s.limit J).rad_bound (fun i => ((D i).frame J).innerRadius.trans_le ((D i).bound J))

omit [Fintype α] in
lemma whole : (s.G ∅).U = disk :=
  (s.limit ∅).whole (Eventually.of_forall fun i => (D i).whole)

lemma cover (h : J ∈ s.T) {j : α} (hj : j ∈ J) : (s.G J).U ⊆ (s.G {j}).U :=
  (s.limit J).mono (s.limit {j}) (s.containment h hj)

end Sample
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! A limiting diagram with all positive masses retained. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι α : Type} {u : Ultrafilter ι} {B r : ℝ} {D : ι → Diagram α B}

structure DiagramLimit (u : Ultrafilter ι) (D : ι → Diagram α B) (r : ℝ)
    (E : Diagram α B) : Prop where
  share : ∀ J, Tendsto (fun i => (D i).share r J) u (𝓝 (E.share r J))
  marks : ∀ J ∈ E.T, MarkLimit u (fun i => (D i).m J) (E.m J)

variable [Fintype α]
namespace Sample
variable (s : Sample u D r)

lemma normalize (E : Diagram α B) (ht : E.T = s.T)
    (hm : ∀ J ∈ E.T, MarkLimit u (fun i => (D i).m J) (E.m J)) :
    DiagramLimit u D r E := by
  have he (J : Finset α) (h : J ∈ E.T) : (E.m J).value r = s.w J*s.Z :=
    tendsto_nhds_unique ((hm J h).toMainLimit.value (E.proper J) r)
      (s.mass (s.active (ht ▸ h)))
  have hs : E.total r = s.Z := by
    have hw : ∑ J ∈ E.T, s.w J = 1 := by
      apply Eq.trans _ (weight_sum s.wt)
      exact Finset.sum_subset (Finset.subset_univ E.T) fun j _ hj =>
        s.zero (by rwa [← ht])
    unfold Diagram.total
    rw [Finset.sum_congr rfl he,← Finset.sum_mul,hw,one_mul]
  refine ⟨?_,hm⟩
  intro J
  have hh : E.share r J = s.w J := by
    unfold Diagram.share
    split
    next h => rw [he J h,hs,mul_div_cancel_right₀ _ s.positive.ne']
    next h => exact (s.zero (by rwa [← ht])).symm
  rw [hh]
  exact s.wt J

def key (J : Finset α) := if J ∈ s.T then J else ∅

lemma key_mem (J : Finset α) : s.key J ∈ s.T := by
  unfold key
  split
  · assumption
  exact s.empty

lemma key_eq {J : Finset α} (h : J ∈ s.T) : s.key J = J := ite_eq_left h

lemma key_sat : Saturated (s.G ∘ s.key) s.T s.Y s.V := by
  intro J hen ht
  have he : joint (s.G ∘ s.key) J = joint s.G J := by
    unfold joint
    have ha : ambient (s.G ∘ s.key) J = ambient s.G J := by
      ext z
      refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
      rw [Function.comp_apply,s.key_eq (hen j hj)]
    rw [ha]
  rw [he] at ht ⊢
  obtain ⟨hj,hs⟩ := s.sat J hen ht
  rw [Function.comp_apply,s.key_eq hj]
  exact ⟨hj,hs⟩

include s in
lemma realize : ∃ E : Diagram α B, DiagramLimit u D r E := by
  choose m hf hm using fun J => (s.recover (s.key_mem J)).2
  have hcov : ∀ J ∈ s.T, ∀ i ∈ J,
      ((s.G ∘ s.key) J).U ⊆ ((s.G ∘ s.key) {i}).U := by
    intro J hJ i hi
    rw [Function.comp_apply,Function.comp_apply,s.key_eq hJ,s.key_eq (s.links hJ i hi)]
    exact s.cover hJ hi
  let E : Diagram α B := ⟨s.Y,s.V,s.order,s.G ∘ s.key,m,s.T,hf,
    fun J => (hf J).innerRadius.symm.trans_le (s.bound _),s.empty,
    by rw [Function.comp_apply,s.key_eq s.empty,s.whole],
    fun _ hJ => s.links hJ,hcov,s.key_sat⟩
  refine ⟨E,s.normalize E rfl ?_⟩
  intro J hJ
  have hh := hm J
  rw [s.key_eq (show J ∈ s.T from hJ)] at hh
  exact hh

end Sample

lemma Controlled.compact (c : Controlled u D r) : ∃ E : Diagram α B, DiagramLimit u D r E :=
  c.sample.elim fun s => s.realize

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Existence of a minimum with a fixed positive barrier coefficient. -/
open Set Filter
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {ι α : Type} [Fintype α] {u : Ultrafilter ι} {B r L ε : ℝ}
  {D : ι → Diagram α B} {E : Diagram α B}

lemma score_control (hl : 0 ≤ L) (he : 0 < ε) {C : ℝ}
    (hh : ∀ᶠ i in (u : Filter ι), (D i).score r L ε ≤ C) : Controlled u D r := by
  intro J d hd hd'
  let A := (C+1)/(d*ε)
  have h : ∀ᶠ i in (u : Filter ι), ((D i).m J).penalty L ≤ A := by
    filter_upwards [hh,hd'] with i hi hi'
    unfold A
    rw [le_div_iff₀ (mul_pos hd he),mul_comm _ (d*ε),mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right hi'
      (mul_nonneg he.le (((D i).frame J).penalty_nonneg hl)))
      (((D i).pad_bound r hl he.le J).trans (by linarith))
  exact ⟨⟨_,h.mono fun i hi => ((D i).frame J).size_bound hl hi⟩,
    ⟨_,h.mono fun i hi => (((D i).frame J).flip (D i).order).size_bound hl
      (by rwa [((D i).proper J).flip_penalty])⟩⟩

lemma DiagramLimit.lower (h : DiagramLimit u D r E) (hl : 0 ≤ L) (he : 0 ≤ ε) {a : ℝ}
    (hs : Tendsto (fun i => (D i).score r L ε) u (𝓝 a)) : E.score r L ε ≤ a := by
  have ht : Tendsto (fun i => ∑ J ∈ E.T, (D i).share r J *
      (parity J+1+ε*((D i).m J).penalty L)) u
      (𝓝 (∑ J ∈ E.T, E.share r J * (parity J+1+ε*(E.m J).penalty L))) :=
    tendsto_finsetSum _ fun J hJ => (h.share J).mul
      ((((h.marks J hJ).penalty (E.proper J) L).const_mul ε).const_add (parity J+1))
  have hp : ∑ J ∈ E.T, E.share r J * (parity J+1+ε*(E.m J).penalty L) = E.score r L ε+1 := by
    rw [E.score_pad]
    exact Finset.sum_subset (Finset.subset_univ E.T) fun J _ hj =>
      by rw [Diagram.share,ite_eq_right hj,zero_mul]
  rw [hp] at ht
  rw [← add_le_add_iff_right (1:ℝ)]
  apply le_of_tendsto_of_tendsto ht (hs.add_const 1)
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [(D i).score_pad]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E.T)
  intro J _ _
  exact mul_nonneg ((D i).share_nonneg r J) (add_nonneg (by linarith [parity_lower J])
    (mul_nonneg he (((D i).frame J).penalty_nonneg hl)))

lemma Diagram.minimum (F : Diagram α B) (r : ℝ) (hl : 0 ≤ L) (he : 0 < ε) :
    ∃ E : Diagram α B, E.Minimal r L ε := by
  let S := Set.range (fun E : Diagram α B => E.score r L ε)
  have hs : S.Nonempty := ⟨_,F,rfl⟩
  have hb : BddBelow S := by
    refine ⟨-1,?_⟩
    rintro _ ⟨E,rfl⟩
    exact E.lower r hl he.le
  obtain ⟨a,_,ha,h⟩ := exists_seq_tendsto_sInf hs hb
  choose D hd using h
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have ht : Tendsto (fun i => (D i).score r L ε) u (𝓝 (sInf S)) :=
    (ha.mono_left hu).congr' (Eventually.of_forall fun i => (hd i).symm)
  have hc : Controlled u D r := score_control (ε := ε) (C := sInf S + 1) hl he
    ((ht.eventually (gt_mem_nhds (lt_add_one (sInf S)))).mono fun _ hi => hi.le)
  obtain ⟨E,hE⟩ := hc.compact
  exact ⟨E,fun K => (hE.lower hl he.le ht).trans (csInf_le hb ⟨K,rfl⟩)⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Removal of the penalty forces every surviving domain to fill the disk. -/
open Set Filter
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma Frame.drain {A : Atlas} {Y V t C : ℝ} {m : Marks} (h : Frame A Y V m)
    (ht : 0 < t) (hb : debit t⁻¹ m ≤ C) :
    1-m.a^2 ≤ t*C ∧ (t*C ≤ 1/2 → m.size ≤ 48*C) := by
  have h1 := mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr h.a_sq)
  have h2 := mul_nonneg (sq_nonneg m.a) m.size_nonneg
  unfold debit at hb
  have h3 : 1-m.a^2 ≤ t*C :=
    (inv_mul_le_iff₀ ht).mp (by linarith)
  exact ⟨h3,fun hh => by nlinarith [m.size_nonneg]⟩

variable {α : Type} [Fintype α] {u : Ultrafilter ℝ} {B r : ℝ}
  {D : ℝ → Diagram α B} {E : Diagram α B}

structure Fading (u : Ultrafilter ℝ) (D : ℝ → Diagram α B) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  upper : r ≤ 4
  tend : Tendsto id u (𝓝 (0:ℝ))
  valid : ∀ᶠ t in (u : Filter ℝ), 0 < t ∧ (D t).Minimal r t⁻¹ (t^2)

namespace Fading
variable (h : Fading u D r)
include h

omit [Fintype α] in
lemma flip : Fading u (fun i => (D i).flip) r :=
  ⟨h.nonneg,h.upper,h.tend,h.valid.mono fun _ hi => ⟨hi.1,hi.2.flip⟩⟩

lemma bounds (J : Finset α) {d : ℝ} (hd : 0 < d)
    (hp : ∀ᶠ t in (u : Filter ℝ), d ≤ (D t).share r J) :
    ∀ᶠ t in (u : Filter ℝ), 1-((D t).m J).a^2 ≤ t*(16/d) ∧
      ((D t).m J).size ≤ 48*(16/d) := by
  have ht := h.tend.mul_const (16/d)
  rw [zero_mul] at ht
  filter_upwards [h.valid,hp,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with t hv hm hs
  have h1 := hv.2.debit_bound (sq_pos_of_pos hv.1) (inv_nonneg.mpr hv.1.le) h.nonneg h.upper J
  have h2 := mul_le_mul_of_nonneg_right hm
    (((D t).frame J).debit_nonneg (inv_nonneg.mpr hv.1.le))
  have h3 := ((D t).frame J).drain hv.1 (C := 16/d)
    (by rw [le_div_iff₀ hd,mul_comm]; exact h2.trans h1)
  exact ⟨h3.1,h3.2 hs.le⟩

lemma controlled : Controlled u D r := by
  intro J d hd hp
  have hp' : ∀ᶠ t in (u : Filter ℝ), d ≤ (D t).flip.share r J := by
    simpa only [Diagram.flip_share] using hp
  exact ⟨⟨_,(h.bounds J hd hp).mono fun _ hi => hi.2⟩,
    ⟨_,(h.flip.bounds J hd hp').mono fun _ hi => hi.2⟩⟩

lemma filled (he : DiagramLimit u D r E) (J : Finset α) (hJ : J ∈ E.T) :
    (E.A J).U = disk := by
  have hp := (E.share_pos r).mpr hJ
  let d := E.share r J / 2
  have hd : 0 < d := half_pos hp
  have hw : ∀ᶠ t in (u : Filter ℝ), d ≤ (D t).share r J :=
    ((he.share J).eventually (lt_mem_nhds (half_lt_self hp))).mono fun _ hi => hi.le
  have ht := h.tend.mul_const (16/d)
  rw [zero_mul] at ht
  have hh := le_of_tendsto_of_tendsto (((he.marks J hJ).a.pow 2).const_sub 1) ht
    ((h.bounds J hd hw).mono fun _ hi => hi.1)
  by_contra hn
  have ha := (E.frame J).pin.site.lt_one (E.center J) hn
  rw [(E.frame J).jac] at ha
  nlinarith [(E.proper J).a]

end Fading

lemma Diagram.fading (F : Diagram α B) (hr : 0 ≤ r) (hr' : r ≤ 4) :
    ∃ (u : Ultrafilter ℝ) (D : ℝ → Diagram α B), Fading u D r := by
  have he (t : ℝ) : ∃ E : Diagram α B, 0 < t → E.Minimal r t⁻¹ (t^2) := by
    by_cases ht : 0 < t
    · obtain ⟨E,hE⟩ := F.minimum r (inv_nonneg.mpr ht.le) (sq_pos_of_pos ht)
      exact ⟨E,fun _ => hE⟩
    exact ⟨F,fun hp => (ht hp).elim⟩
  choose D hD using he
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (𝓝[>] (0:ℝ))
  exact ⟨u,D,hr,hr',tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds),
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).filter_mono hu |>.mono
      fun t ht => ⟨ht,hD t ht⟩⟩

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Evaluation of the inclusion-exclusion sum at a diagram of full disks. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

variable {A : Atlas} {m : Marks} {Y V : ℝ}

lemma Atlas.Pin.ident (h : A.Pin) (he : A.U = disk) : EqOn A.inn id disk := by
  have hv := h.center.inverse
  rw [h.center.whole he,mul_one] at hv
  have hs := (h.center.rigidity zero_disk (by rwa [dslope_same])).2
  have ht := h.site.out_tendsto h.center
  rw [h.tip] at ht
  have := circ_nb one_circ
  have hu := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := disk) (a := (1:ℂ)))).mul_const
    (dslope A.out 0 0)
  rw [one_mul] at hu
  have hf : dslope A.out 0 0 = 1 := tendsto_nhds_unique hu
    (ht.congr' (Eventually.mono self_mem_nhdsWithin hs))
  intro z hz
  have hz' := hs z hz
  rw [hf,mul_one] at hz'
  simpa only [hz',id_eq] using A.left z hz

lemma Atlas.Site.identity {x : ℂ} (hx : A.Site x) (h : A.Pin) (he : A.U = disk) :
    A.reflected x = x ∧ A.J x = 1 := by
  have hi : A.reflected =ᶠ[𝓝[disk] x] id := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [A.refl_in (he.symm ▸ hz)]
    exact h.ident he hz
  have := circ_nb hx.circ
  refine ⟨tendsto_nhds_unique (hx.diff.continuousAt.continuousWithinAt.tendsto
    (s := disk)) ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' hi.symm),?_⟩
  rw [Atlas.J,boundary_deriv hx.circ hx.diff differentiableAt_id hi,deriv_id,norm_one]

def baseWeight (Y V r : ℝ) :=
  Real.exp (3/4*leftLog Y + 3*r/8*(leftLog V+pairLog V Y))

lemma Frame.base (h : Frame A Y V m) (he : A.U = disk) (r : ℝ) :
    m.value r = baseWeight Y V r := by
  have hy := h.second.site.identity h.pin he
  have hv := h.third.site.identity h.pin he
  have h1 := h.pin.site.identity h.pin he
  have hY := point_inj (h.second.image.symm.trans hy.1)
  have hV := point_inj (h.third.image.symm.trans hv.1)
  simp only [Marks.value,Marks.logValue,Marks.lz,← h.innerRadius,h.pin.center.whole he,← h.jac,h1.2,
    ← h.second.jac,hy.2,← h.third.jac,hv.2,hY,hV,Real.log_one,mul_zero,zero_add,baseWeight]

variable {α : Type} [Fintype α] {B : ℝ}

omit [Fintype α] in
lemma parity_sum (S : Finset α) : 0 ≤ ∑ J ∈ S.powerset, parity J := by
  have he := Finset.prod_one_add (f := fun _ : α => (-1:ℝ)) S
  simp only [Finset.prod_const] at he
  unfold parity
  rw [← he]
  exact pow_nonneg (by norm_num) _

namespace Diagram
variable (D : Diagram α B)
def atoms := Finset.univ.filter fun j : α => ({j} : Finset α) ∈ D.T

lemma full_powerset (h : ∀ J ∈ D.T, (D.A J).U = disk) : D.T = D.atoms.powerset := by
  ext J
  rw [Finset.mem_powerset]
  refine ⟨fun hj i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.links J hj i hi⟩,?_⟩
  intro hj
  have hen : enabled D.T J := fun i hi => (Finset.mem_filter.mp (hj hi)).2
  have he : disk ⊆ joint D.A J := joint_test isPreconnected_ball zero_disk Subset.rfl
    (fun i hi => (h {i} (hen i hi)).ge)
  exact (touch_lift D.sat hen he
    ⟨circ_closure one_circ,circ_closure (point_mem _),circ_closure (point_mem _)⟩).1

omit [Fintype α] in
lemma score_zero (r : ℝ) : D.score r 0 0 =
    (∑ J ∈ D.T, (D.m J).value r * parity J) / D.total r := by
  simp only [score,Motion.objective,zero_mul,add_zero]

lemma full_score (h : ∀ J ∈ D.T, (D.A J).U = disk) (r : ℝ) : 0 ≤ D.score r 0 0 := by
  rw [score_zero]
  apply div_nonneg _ (D.total_pos r).le
  have he : (∑ J ∈ D.T, (D.m J).value r * parity J) =
      ∑ J ∈ D.T, baseWeight D.Y D.V r * parity J :=
    Finset.sum_congr rfl fun J hj => by rw [(D.frame J).base (h J hj)]
  rw [he,← Finset.mul_sum,D.full_powerset h]
  exact mul_nonneg (Real.exp_pos _).le (parity_sum _)

end Diagram
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Nonnegativity of the finite signed sum for general diagrams. -/
open Set Filter
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma Marks.relax (m : Marks) {u : Ultrafilter ℝ} (hu : Tendsto id u (𝓝 (0:ℝ))) :
    Tendsto (fun t => t^2*m.penalty t⁻¹) u (𝓝 0) := by
  have h := (hu.mul_const (Real.log m.R)).add ((hu.pow 2).mul_const (m.penalty 0))
  rw [zero_mul,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_mul,zero_add] at h
  apply h.congr'
  apply Eventually.of_forall
  intro t
  change t*Real.log m.R+t^2*m.penalty 0 = t^2*m.penalty t⁻¹
  by_cases ht : t = 0
  · simp [ht]
  unfold penalty
  field_simp
  ring

namespace Diagram
variable {α : Type} [Fintype α] {B r : ℝ} (D : Diagram α B)

lemma no_pad (r : ℝ) : D.score r 0 0 = ∑ J, D.share r J * parity J := by
  simp only [D.score_eq,zero_mul,add_zero]

lemma no_pad_le {L ε : ℝ} (r : ℝ) (hl : 0 ≤ L) (he : 0 ≤ ε) :
    D.score r 0 0 ≤ D.score r L ε := by
  rw [no_pad,score_eq]
  exact Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg he ((D.frame J).penalty_nonneg hl)))
    (D.share_nonneg _ _)

lemma fade {u : Ultrafilter ℝ} (hu : Tendsto id u (𝓝 (0:ℝ))) (r : ℝ) :
    Tendsto (fun t => D.score r t⁻¹ (t^2)) u (𝓝 (D.score r 0 0)) := by
  rw [no_pad]
  simp_rw [D.score_eq]
  refine tendsto_finsetSum _ fun J _ => ?_
  simpa only [add_zero] using
    (((D.m J).relax hu).const_add (parity J)).const_mul (D.share r J)

lemma nonneg (hr : 0 ≤ r) (hr' : r ≤ 4) : 0 ≤ D.score r 0 0 := by
  obtain ⟨u,F,hF⟩ := D.fading hr hr'
  obtain ⟨E,hE⟩ := hF.controlled.compact
  have ht : Tendsto (fun t => (F t).score r 0 0) u (𝓝 (E.score r 0 0)) := by
    simp_rw [no_pad]
    exact tendsto_finsetSum _ fun J _ => (hE.share J).mul_const (parity J)
  refine le_trans (E.full_score (hF.filled hE) r)
    (le_of_tendsto_of_tendsto ht (D.fade hF.tend r) ?_)
  filter_upwards [hF.valid] with t h
  exact ((F t).no_pad_le r (inv_nonneg.mpr h.1.le) (sq_nonneg t)).trans (h.2 D)

theorem signed (hr : 0 ≤ r) (hr' : r ≤ 4) :
    0 ≤ ∑ J ∈ D.T, parity J * (D.m J).value r := by
  have h := D.nonneg hr hr'
  rw [score_zero] at h
  have hh := (le_div_iff₀ (D.total_pos r)).mp h
  rw [zero_mul] at hh
  simpa only [mul_comm (parity _)] using hh

end Diagram
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Coalescence in the real chart at the first mark. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def backAngle (t : ℝ) := -1/t

lemma point_back {t : ℝ} (ht : 0 < t) : point (backAngle t) = cay (t:ℂ) := by
  have h1 := cay_ne (z := (backAngle t:ℂ)) (by simp)
  have h2 := cay_ne (z := (t:ℂ)) (by simp)
  have hn := ofReal_ne_zero.mpr ht.ne'
  rw [point,cay,cay,neg_div',div_eq_div_iff h1 h2]
  unfold backAngle
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma back_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : backAngle x < backAngle y := by
  rw [backAngle,backAngle,div_lt_div_iff₀ hx (hx.trans h)]
  linarith

lemma left_back {x : ℝ} (hx : 0 < x) : leftLog (backAngle x) = Real.log x + leftLog x := by
  have he : 1+backAngle x^2 = (1+x^2)/x^2 := by unfold backAngle; field_simp; ring
  unfold leftLog
  rw [he,Real.log_div (charge_positive _).ne' (by positivity),Real.log_pow]
  push_cast
  ring

lemma pair_back {x y : ℝ} (hx : 0 < x) (h : x < y) :
    pairLog (backAngle x) (backAngle y) = pairLog x y := by
  have hy := hx.trans h
  have he : backAngle y - backAngle x = (y-x)/(x*y) := by unfold backAngle; field_simp; ring
  rw [pairLog,pairLog,he,Real.log_div (sub_ne_zero.mpr h.ne') (by positivity),
    Real.log_mul hx.ne' hy.ne',left_back hx,left_back hy]
  ring

lemma pinch_left {X : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto X (𝓝[>] 0) (𝓝 0))
    (hs : Tendsto (fun t => X t/t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => leftLog (backAngle (X t)) - Real.log t) (𝓝[>] 0) (𝓝 (Real.log a)) := by
  have ht : Tendsto (fun t => leftLog (X t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [leftLog,zero_pow (by decide : 2 ≠ (0:ℕ)),add_zero,Real.log_one,neg_zero,zero_div]
      using (((hx.pow 2).const_add 1).log (charge_positive 0).ne').neg.div_const 2
  have hh := (hs.log ha.ne').add ht
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,hs.eventually (lt_mem_nhds ha)] with t ht' hp
  have hy := (div_pos_iff_of_pos_right ht').mp hp
  rw [left_back hy,Real.log_div hy.ne' (show 0 < t from ht').ne']
  ring

lemma pinch_pair {X Y : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : Tendsto X (𝓝[>] 0) (𝓝 0)) (hy : Tendsto Y (𝓝[>] 0) (𝓝 0))
    (hs : Tendsto (fun t => X t/t) (𝓝[>] 0) (𝓝 a))
    (ht : Tendsto (fun t => Y t/t) (𝓝[>] 0) (𝓝 (a*2))) :
    Tendsto (fun t => pairLog (backAngle (X t)) (backAngle (Y t)) - Real.log t)
      (𝓝[>] 0) (𝓝 (Real.log a)) := by
  have hd := ht.sub hs
  rw [show a*2-a = a by ring] at hd
  have hz (Z : ℝ → ℝ) (hh : Tendsto Z (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun t => leftLog (Z t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [leftLog,zero_pow (by decide : 2 ≠ (0:ℕ)),add_zero,Real.log_one,neg_zero,zero_div]
      using (((hh.pow 2).const_add 1).log (charge_positive 0).ne').neg.div_const 2
  have hh := ((hd.log ha.ne').add (hz X hx)).add (hz Y hy)
  rw [add_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,hs.eventually (lt_mem_nhds ha),hd.eventually (lt_mem_nhds ha)]
    with t ht' hp hq
  have ht0 : 0 < t := ht'
  have h1 := (div_pos_iff_of_pos_right ht0).mp hp
  rw [← sub_div] at hq
  have h2 := (div_pos_iff_of_pos_right ht0).mp hq
  rw [pair_back h1 (sub_pos.mp h2),pairLog,← sub_div,Real.log_div h2.ne' ht0.ne']
  ring

namespace Atlas
variable {A : Atlas}

def liftReal (A : Atlas) (t : ℝ) := (A.half (t:ℂ)).re

namespace Pin
variable (h : A.Pin)
include h

lemma lift_limit :
    Tendsto A.liftReal (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => A.liftReal t/t) (𝓝[>] 0) (𝓝 (A.J 1)) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hu := h.hol.continuousAt.tendsto.comp ht
  rw [h.zero] at hu
  have hd := (h.hol.dslope 0).continuousAt.tendsto.comp ht
  rw [dslope_same,h.derivative] at hd
  have hh := continuous_re.continuousAt.tendsto.comp hd
  rw [ofReal_re] at hh
  have hz := continuous_re.continuousAt.tendsto.comp hu
  rw [zero_re] at hz
  refine ⟨hz,hh.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn := ofReal_ne_zero.mpr (show 0 < t from ht').ne'
  rw [Function.comp_apply,Function.comp_apply,dslope_of_ne _ hn,slope_def_field,h.zero,
    sub_zero,sub_zero,div_ofReal_re]
  rfl

lemma lift_twice :
    Tendsto (fun t => A.liftReal (2*t)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => A.liftReal (2*t)/t) (𝓝[>] 0) (𝓝 (A.J 1*2)) := by
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
        (a := (0:ℝ)) (s := Ioi 0))).const_mul 2,
      Eventually.mono self_mem_nhdsWithin fun _ hp => mul_pos two_pos hp⟩
  exact ⟨h.lift_limit.1.comp ht,((h.lift_limit.2.comp ht).mul_const 2).congr'
    (Eventually.of_forall fun t => by simp only [Function.comp_apply]; ring)⟩

end Pin
end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Producing a three-mark diagram from a chart pinned at one mark. -/
open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

namespace Atlas
variable {A : Atlas}

def initial (A : Atlas) (p q t : ℝ) : Marks :=
  ⟨A.innerRadius,A.J 1,A.J (cay (2*t:ℝ)),A.J (cay (t:ℂ)),backAngle (A.liftReal (2*t)),backAngle (A.liftReal t),p,q⟩

lemma two_scale : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
      (a := (0:ℝ)) (s := Ioi 0))).const_mul 2,
    Eventually.mono self_mem_nhdsWithin fun _ hp => mul_pos two_pos hp⟩

namespace Pin
variable (h : A.Pin)
include h

lemma mark_interval : ∃ p q : ℝ, p ≤ q ∧ label A q (-p) := by
  obtain ⟨r,hr,_,hf⟩ := (h.site.clear h.center).radius
  rw [h.tip] at hf
  refine ⟨-(2/(8*r)),2/(8*r),neg_le_self (by positivity),?_⟩
  intro z hz hn
  have hd : 8*r ≤ dist z 1 := le_of_not_gt fun hh => hn (hf _ hz hh)
  have hn' : z ≠ 1 := dist_pos.mp (by linarith)
  have ht := point_dist (coord z)
  rw [point_coord hz hn'] at ht
  have hm : 0 < ‖I+(coord z:ℂ)‖ := norm_pos_iff.mpr (cay_ne (by simp))
  rw [ht,le_div_iff₀ hm] at hd
  have hx := real_base (coord z)
  have hh : |coord z| ≤ ‖I+(coord z:ℂ)‖ := by nlinarith [sq_abs (coord z)]
  have hq : |coord z| ≤ 2/(8*r) := hh.trans ((le_div_iff₀ (by positivity : 0 < 8*r)).mpr (by linarith))
  exact ⟨coord z,by rw [neg_neg]; exact abs_le.mp hq,(point_coord hz hn').symm⟩

lemma position :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Position A (backAngle t) (backAngle (A.liftReal t)) (A.J (cay t)) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hc : ContinuousAt A.chart 0 := by
    have hh : ContinuousAt A.reflected (cay 0) := by rw [cay_zero]; exact h.site.diff.continuousAt
    exact hh.comp (cay_diff (by simp : I+(0:ℂ) ≠ 0)).continuousAt
  have hn : 1+A.chart 0 ≠ 0 := by rw [chart,cay_zero,h.tip]; norm_num
  have ha := h.site.positive h.center
  filter_upwards [self_mem_nhdsWithin,ht.eventually h.near,
    h.real.filter_mono nhdsWithin_le_nhds,((hc.tendsto.comp ht).const_add 1).eventually_ne hn,
    h.lift_limit.2.eventually (lt_mem_nhds ha)] with t hp hu hh hm hi
  have hv := (div_pos_iff_of_pos_right (show 0 < t from hp)).mp hi
  have he : (A.liftReal t:ℂ) = A.half t := Complex.ext (by simp [liftReal]) (by simp [hh])
  constructor
  · rw [point_back hp]; exact ⟨cay_real _,hu⟩
  · change 1 + A.chart t ≠ 0 at hm
    rw [point_back hp,point_back hv,he,half,planar,Function.comp_apply,cay_port hm]
    rfl
  rw [point_back hp]

lemma initial_frame {p q : ℝ} (hpq : p ≤ q) (hl : label A q (-p)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Frame A (backAngle (2*t)) (backAngle t) (A.initial p q t) := by
  have ha := h.site.positive h.center
  have ht := h.lift_twice.1.const_mul p
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,h.position,two_scale.eventually h.position,
    h.lift_limit.2.eventually (lt_mem_nhds ha),
    h.lift_limit.2.eventually_lt h.lift_twice.2 (by linarith),
    ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with t h0 hv hy hi hj hk
  have ht0 : 0 < t := h0
  have h1 := (div_pos_iff_of_pos_right ht0).mp hi
  have h2 := (div_lt_div_iff_of_pos_right ht0).mp hj
  exact ⟨h,hy,hv,rfl,rfl,back_lt h1 h2,(div_lt_iff₀ (h1.trans h2)).mpr hk,hpq,hl⟩

lemma jac_limit : Tendsto (fun t : ℝ => A.J (cay t)) (𝓝[>] 0) (𝓝 (A.J 1)) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hc := (cay_diff (by simp : I+(0:ℂ) ≠ 0)).continuousAt.tendsto.comp ht
  rw [cay_zero] at hc
  exact ((h.site.local_chart h.center).1.deriv.continuousAt.tendsto.comp hc).norm

end Pin
end Atlas

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The single boundary exponent from the fusion of the three marks. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open Real

def referenceLog (r t : ℝ) :=
  3/4*(log t+log 2) + 3*r/8*(log t+log t)

def Atlas.term (A : Atlas) (k : ℕ) := exp (rate k * log A.innerRadius) * A.J 1 ^ k

namespace Atlas.Pin
variable {A : Atlas} (h : A.Pin)
include h

lemma log_weight (p q r : ℝ) :
    Tendsto (fun t => (A.initial p q t).logValue r - referenceLog r t) (𝓝[>] 0)
      (𝓝 (exponent r * log A.innerRadius + arms r * log (A.J 1))) := by
  have ha := h.site.positive h.center
  have h1 := pinch_left ha h.lift_limit.1 h.lift_limit.2
  have h2 := pinch_left (mul_pos ha two_pos) h.lift_twice.1 h.lift_twice.2
  have h3 := pinch_pair ha h.lift_limit.1 h.lift_twice.1 h.lift_limit.2 h.lift_twice.2
  have hc := h.jac_limit.log ha.ne'
  have hb := hc.comp two_scale
  have hp := (((hb.const_add (log (A.J 1))).const_mul (5/8)).const_add
    (exponent r * log A.innerRadius)).add (hc.const_mul (middle r))
  have hh := hp.add (((h2.sub_const (log 2)).const_mul (3/4)).add
    ((h1.add h3).const_mul (3*r/8)))
  rw [log_mul ha.ne' (by norm_num : (2:ℝ) ≠ 0),add_sub_cancel_right] at hh
  have he : exponent r * log A.innerRadius + 5/8*(log (A.J 1)+log (A.J 1)) +
        middle r * log (A.J 1) + (3/4*log (A.J 1)+3*r/8*(log (A.J 1)+log (A.J 1))) =
      exponent r * log A.innerRadius + arms r * log (A.J 1) := by rw [← collapse r]; ring
  rw [he] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply,initial,Marks.logValue,Marks.lz,referenceLog]
  ring

lemma term_limit (p q : ℝ) {k : ℕ} (hk : 4 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 6) :
    Tendsto (fun t => (A.initial p q t).value (force k) / exp (referenceLog (force k) t))
      (𝓝[>] 0) (𝓝 (A.term k)) := by
  obtain ⟨_,_,h1,h2⟩ := chosen_force hk hk'
  have ht := (h.log_weight p q (force k)).rexp
  rw [h1,h2,exp_add,← log_pow,exp_log (pow_pos (h.site.positive h.center) _)] at ht
  exact ht.congr' (Eventually.of_forall fun _ => exp_sub _ _)

end Atlas.Pin

structure Single (α : Type) where
  A : Finset α → Atlas
  T : Finset (Finset α)
  pin : ∀ J, (A J).Pin
  empty : ∅ ∈ T
  whole : (A ∅).U = disk
  links : ∀ J ∈ T, enabled T J
  cover : ∀ J ∈ T, ∀ i ∈ J, (A J).U ⊆ (A {i}).U
  sat : ∀ J, enabled T J → (1:ℂ) ∈ closure (joint A J) → J ∈ T ∧ joint A J ⊆ (A J).U

namespace Single
variable {α : Type} [Fintype α] (S : Single α)

lemma signed {k : ℕ} (hk : 4 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 6) :
    0 ≤ ∑ J ∈ S.T, parity J * (S.A J).term k := by
  choose p q hpq hl using fun J => (S.pin J).mark_interval
  obtain ⟨B,hB⟩ := (Set.finite_range (fun J => (S.A J).innerRadius)).bddAbove
  have ht := tendsto_finsetSum S.T fun J _ =>
    ((S.pin J).term_limit (p J) (q J) hk hk').const_mul (parity J)
  apply ge_of_tendsto ht
  have he := eventually_all.mpr fun J => (S.pin J).initial_frame (hpq J) (hl J)
  filter_upwards [he,self_mem_nhdsWithin] with t h ht'
  have h0 : 0 < t := ht'
  let D : Diagram α B := ⟨_,_,back_lt h0 (by linarith : t < 2*t),S.A,
    fun J => (S.A J).initial (p J) (q J) t,S.T,h,
    fun J => hB (mem_range_self J),S.empty,S.whole,S.links,S.cover,
    fun J hj hh => S.sat J hj hh.1⟩
  have hf := chosen_force hk hk'
  simp only [← mul_div_assoc,← Finset.sum_div]
  exact div_nonneg (D.signed (by linarith [hf.1] : 0 ≤ force k) hf.2.1.le) (exp_pos _).le

end Single
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Inclusion-exclusion viewed as differences on the finite subset lattice. -/
open Finset
open scoped Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {α : Type} [DecidableEq α]

def diffSet (f : Finset α → ℝ) (K J : Finset α) :=
  ∑ I ∈ J.powerset, parity I * f (K ∪ I)

lemma diff_empty (f : Finset α → ℝ) (K : Finset α) : diffSet f K ∅ = f K := by
  simp [diffSet,parity]

lemma diff_insert (f : Finset α → ℝ) (K : Finset α) {J : Finset α} {j : α} (hj : j ∉ J) :
    diffSet f K (insert j J) = diffSet f K J - diffSet f (insert j K) J := by
  unfold diffSet
  rw [sum_powerset_insert hj,sub_eq_add_neg,← sum_neg_distrib]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro I hI
  have hn : j ∉ I := fun h => hj (mem_powerset.mp hI h)
  rw [parity,parity,card_insert_of_notMem hn,pow_succ,union_insert,insert_union]
  ring

lemma diff_hit {f : Finset α → ℝ} {j : α} (hf : ∀ I, j ∈ I → f I = 0)
    (K : Finset α) {J : Finset α} (hj : j ∈ J) : diffSet f K J = diffSet f K (J.erase j) := by
  have he : diffSet f (insert j K) (J.erase j) = 0 :=
    sum_eq_zero fun I _ => mul_eq_zero_of_right _ (hf _ (mem_union_left _ (mem_insert_self _ _)))
  have hh := diff_insert f K (notMem_erase j J)
  rwa [insert_erase hj,he,sub_zero] at hh

lemma diff_const (c : ℝ) (K : Finset α) {J : Finset α} (h : J.Nonempty) :
    diffSet (fun _ => c) K J = 0 := by
  obtain ⟨j,hj⟩ := h
  have hh := diff_insert (fun _ => c) K (notMem_erase j J)
  rw [insert_erase hj] at hh
  exact hh.trans (sub_self _)

lemma diff_expand (f : Finset α → ℝ) (I L : Finset α) :
    (∑ K ∈ L.powerset, if I ∩ L ⊆ K then diffSet f (I ∪ K) (L \ K) else 0) = f I := by
  induction L using Finset.induction_on with
  | empty => simp [diff_empty]
  | @insert j L hj ih =>
    rw [sum_powerset_insert hj,← sum_add_distrib,← ih]
    refine sum_congr rfl ?_
    intro K hK
    have hn : j ∉ K := fun h => hj (mem_powerset.mp hK h)
    have hsub : I ∩ insert j L ⊆ insert j K ↔ I ∩ L ⊆ K := by
      constructor
      · intro h i hi
        obtain ⟨h1,h2⟩ := mem_inter.mp hi
        exact (mem_insert.mp (h (mem_inter.mpr ⟨h1,mem_insert_of_mem h2⟩))).resolve_left
          (fun he => hj (he ▸ h2))
      intro h i hi
      obtain ⟨h1,h2⟩ := mem_inter.mp hi
      rcases mem_insert.mp h2 with rfl|h2
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (h (mem_inter.mpr ⟨h1,h2⟩))
    have hd : j ∉ L \ K := fun h => hj (mem_sdiff.mp h).1
    rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem hd,union_insert]
    by_cases hm : j ∈ I
    · have hno : ¬ I ∩ insert j L ⊆ K := fun h =>
        hn (h (mem_inter.mpr ⟨hm,mem_insert_self _ _⟩))
      simp only [hno,ite_false,zero_add,hsub,insert_eq_of_mem (mem_union_left K hm)]
    have heq : I ∩ insert j L = I ∩ L := by ext; simp; grind
    rw [heq] at hsub
    simp only [hsub,heq,insert_sdiff_of_notMem L hn,diff_insert f (I ∪ K) hd]
    split <;> ring

variable [Fintype α]

def atom (f : Finset α → ℝ) (K : Finset α) := diffSet f K (univ \ K)

lemma inversion (f : Finset α → ℝ) (I : Finset α) :
    (∑ K : Finset α, if I ⊆ K then atom f K else 0) = f I := by
  have hh := diff_expand f I univ
  rw [powerset_univ,inter_univ] at hh
  refine Eq.trans (sum_congr rfl ?_) hh
  intro K _
  split
  next h => rw [union_eq_right.mpr h]; rfl
  rfl

lemma atom_factor (f : Finset α → ℝ) (h : f ∅ = 0) (η : ℝ) (I : Finset α) :
    Real.exp (η*f I) =
      ∏ K : Finset α, if I ⊆ K then 1 else Real.exp (-η*atom f K) := by
  have he : (∑ K : Finset α, atom f K) = 0 := by simpa using (inversion f ∅).trans h
  have ht : f I = ∑ K : Finset α, (if I ⊆ K then 0 else -atom f K) := by
    calc
      _ = (∑ K : Finset α, if I ⊆ K then atom f K else 0) - ∑ K : Finset α, atom f K := by
        rw [inversion,he,sub_zero]
      _ = _ := by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by split <;> simp
  rw [ht,mul_sum,Real.exp_sum]
  exact prod_congr rfl fun _ _ => by split <;> simp

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Removing exponential weights whose logarithms have positive mixed differences. -/
open Finset
open scoped Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
variable {α : Type} [DecidableEq α]

def alt (f : Finset α → ℝ) (L : Finset α) :=
  ∑ I ∈ L.powerset, parity I * f I

def mask (K : Finset α) (t : ℝ) (I : Finset α) := if I ⊆ K then 1 else t

lemma alt_mask (f : Finset α → ℝ) (K : Finset α) (t : ℝ) (L : Finset α) :
    alt (fun I => f I * mask K t I) L = t * alt f L + (1-t) * alt f (L ∩ K) := by
  unfold alt
  have he : (∑ I ∈ (L ∩ K).powerset, parity I * f I) =
      ∑ I ∈ L.powerset, if I ⊆ K then parity I * f I else 0 := by
    rw [← sum_filter]
    congr 1
    ext
    simp
  rw [he,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro I _
  unfold mask
  by_cases h : I ⊆ K <;> simp only [h,ite_true,ite_false] <;> ring

variable [Fintype α]
def masked (f d : Finset α → ℝ) (η : ℝ) (T : Finset (Finset α)) (I : Finset α) :=
  f I * ∏ K ∈ T, mask K (Real.exp (-η * atom d K)) I

lemma masked_pos (f d : Finset α → ℝ) (η : ℝ) (hf : ∀ L, 0 ≤ alt f L)
    (hη : 0 ≤ η) (hd : ∀ K ≠ univ, 0 ≤ atom d K) (T : Finset (Finset α)) (L : Finset α) :
    0 ≤ alt (masked f d η T) L := by
  induction T using Finset.induction_on generalizing L with
  | empty => simpa [alt,masked] using hf L
  | @insert K T hK ih =>
    have he : masked f d η (insert K T) = fun I =>
        masked f d η T I * mask K (Real.exp (-η*atom d K)) I := by
      ext I
      rw [masked,masked,prod_insert hK]
      ring
    rw [he]
    by_cases hk : K = univ
    · subst K
      simpa [mask] using ih L
    rw [alt_mask]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (ih _))
      (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (hd K hk)))) (ih _))

lemma transfer (f d : Finset α → ℝ) (η : ℝ) (hf : ∀ L, 0 ≤ alt f L)
    (h0 : f ∅ = 1) (d0 : d ∅ = 0) (hη : 0 ≤ η) (hd : ∀ K ≠ univ, 0 ≤ atom d K) :
    1 - Real.exp (-η * atom d ∅) ≤ alt (fun I => f I * Real.exp (η * d I)) univ := by
  let T : Finset (Finset α) := univ.erase ∅
  have he : (fun I => f I * Real.exp (η * d I)) = fun I =>
      masked f d η T I * mask ∅ (Real.exp (-η * atom d ∅)) I := by
    ext I
    rw [atom_factor d d0,masked]
    unfold mask T
    rw [mul_assoc,prod_erase_mul _ (fun K => if I ⊆ K then (1:ℝ) else Real.exp (-η * atom d K)) (mem_univ ∅)]
  rw [he,alt_mask,inter_empty]
  have hz : alt (masked f d η T) ∅ = 1 := by simp [alt,masked,parity,h0,mask]
  rw [hz,mul_one]
  exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (masked_pos f d η hf hη hd T _))

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Domains with finitely many channels removed. -/
open Set Metric Filter
open scoped Topology Classical ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open LandingRiemannMap

structure Channel where
  K : Set ℂ
  compact : IsCompact K
  conn : IsConnected K
  reaches : (circ ∩ K).Nonempty
  zero : 0 ∉ K
  tip : 1 ∉ K

namespace Channel
variable {α : Type} (C : α → Channel)

def wall (J : Finset α) := ⋃ i ∈ J, (C i).K
def water (J : Finset α) (r : ℝ) := ball (0:ℂ) r \ wall C J
def inlet (J : Finset α) := connectedComponentIn (water C J 1) 0
def active (J : Finset α) := (1:ℂ) ∈ closure (inlet C J)

lemma wall_mem {J : Finset α} {z : ℂ} :
    z ∈ wall C J ↔ ∃ i ∈ J, z ∈ (C i).K := by simp [wall]

lemma wall_compact (J : Finset α) : IsCompact (wall C J) :=
  J.finite_toSet.isCompact_biUnion (f := fun i => (C i).K) fun i _ => (C i).compact

lemma wall_zero (J : Finset α) : 0 ∉ wall C J := by
  rintro h
  obtain ⟨i,_,hi⟩ := (wall_mem C).mp h
  exact (C i).zero hi

lemma wall_tip (J : Finset α) : 1 ∉ wall C J := by
  rintro h
  obtain ⟨i,_,hi⟩ := (wall_mem C).mp h
  exact (C i).tip hi

lemma wall_conn {S : Set ℂ} (h : IsConnected S) (hs : circ ⊆ S) (J : Finset α) :
    IsConnected (S ∪ wall C J) := by
  induction J using Finset.induction_on with
  | empty => simpa [wall]
  | @insert i J hi ih =>
    obtain ⟨z,hz,hz'⟩ := (C i).reaches
    rw [show S ∪ wall C (insert i J) = S ∪ wall C J ∪ (C i).K by
      ext; simp [wall_mem,or_left_comm,or_comm]]
    exact IsConnected.union ⟨z,Or.inl (hs hz),hz'⟩ ih (C i).conn

lemma wall_mono {I J : Finset α} (h : I ⊆ J) : wall C I ⊆ wall C J := by
  intro z hz
  obtain ⟨i,hi,hz'⟩ := (wall_mem C).mp hz
  exact (wall_mem C).mpr ⟨i,h hi,hz'⟩

lemma water_open (J : Finset α) (r : ℝ) : IsOpen (water C J r) :=
  isOpen_ball.sdiff (wall_compact C J).isClosed

lemma water_zero (J : Finset α) {r : ℝ} (hr : 0 < r) : 0 ∈ water C J r :=
  ⟨mem_ball_self hr,wall_zero C J⟩

lemma water_mono {I J : Finset α} (h : I ⊆ J) {r R : ℝ} (hr : r ≤ R) :
    water C J r ⊆ water C I R :=
  fun _ hz => ⟨ball_subset_ball hr hz.1,fun hi => hz.2 (wall_mono C h hi)⟩

lemma inlet_zero (J : Finset α) : 0 ∈ inlet C J :=
  mem_connectedComponentIn (water_zero C J zero_lt_one)

lemma inlet_sub (J : Finset α) : inlet C J ⊆ water C J 1 :=
  connectedComponentIn_subset _ _

lemma inlet_disk (J : Finset α) : inlet C J ⊆ disk :=
  fun _ hz => (inlet_sub C J hz).1

lemma inlet_mono {I J : Finset α} (h : I ⊆ J) : inlet C J ⊆ inlet C I :=
  connectedComponentIn_mono _ (water_mono C h le_rfl)

lemma active_mono {I J : Finset α} (h : I ⊆ J) : active C J → active C I :=
  fun ha => closure_mono (inlet_mono C h) ha

lemma inlet_empty : inlet C ∅ = disk := by
  rw [inlet,show water C ∅ 1 = disk by simp [water,wall,disk]]
  exact isPreconnected_ball.connectedComponentIn zero_disk

lemma active_empty : active C ∅ := by
  rw [active,inlet_empty]
  exact cap_closure one_circ ⟨1,zero_lt_one,inter_subset_right⟩

lemma inlet_compl (J : Finset α) : IsPreconnected (inlet C J)ᶜ := by
  have hc : IsConnected (water C J 1)ᶜ := by
    rw [water,compl_sdiff,union_comm]
    exact wall_conn C (isConnected_compl_ball 0 zero_lt_one)
      (fun z hz h => (ne_of_lt (in_disk.mp h)) (on_circ.mp hz)) J
  have hh := isConnected_compl_connectedComponentIn (water_open C J 1).isClosed_compl hc
    (notMem_compl_iff.mpr (water_zero C J zero_lt_one))
  rw [compl_compl] at hh
  exact hh.isPreconnected

lemma inlet_cap {J : Finset α} (h : active C J) : Cap (inlet C J) 1 := by
  refine cap_attach (V := water C J 1) ?_ Subset.rfl (inlet_disk C J) h
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (wall_compact C J).isClosed.isOpen_compl
    (1:ℂ) (wall_tip C J)
  exact ⟨r,hr,fun _ hz => ⟨hz.2,hb hz.1⟩⟩

lemma inlet_atlas (J : Finset α) :
    ∃ A : Atlas, A.U = inlet C J ∧ A.Centered ∧ (active C J → A.Pin) := by
  obtain ⟨A,hA,hc⟩ := atlas_exists (water_open C J 1).connectedComponentIn
    isPreconnected_connectedComponentIn (inlet_disk C J) (inlet_compl C J) (inlet_zero C J)
  change A.Centered at hc
  by_cases ha : active C J
  · have hs : A.Site 1 := ⟨one_circ,hA.symm ▸ inlet_cap C ha⟩
    have hy := hs.image
    have ht := Atlas.rotateSites one_circ hy one_circ
      (show A.Site (1*1) by rw [one_mul]; exact hs)
    have he : (A.twist one_circ hy).U = A.U := by
      ext z
      change 1*z ∈ A.U ↔ _
      rw [one_mul]
    have hp := hc.twist one_circ hy
    refine ⟨_,he.trans hA,hp,fun _ => ⟨hp,ht.1,?_⟩⟩
    rw [ht.2.1,one_mul,mul_comm,circle_mul hy]
  exact ⟨_,hA,hc,fun h => (ha h).elim⟩

def chart (J : Finset α) := (inlet_atlas C J).choose
lemma chart_domain (J : Finset α) : (chart C J).U = inlet C J :=
  (inlet_atlas C J).choose_spec.1
lemma chart_center (J : Finset α) : (chart C J).Centered :=
  (inlet_atlas C J).choose_spec.2.1
lemma chart_pin {J : Finset α} (h : active C J) : (chart C J).Pin :=
  (inlet_atlas C J).choose_spec.2.2 h

end Channel
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Restriction inequalities for the components of the complement. -/
open Set Metric Filter
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma rate_pos {k : ℝ} (h : 4 ≤ k) (h' : k ≤ 6) : 0 < rate k := by
  obtain ⟨hp,_,_,he⟩ := chosen_force h h'
  rw [← he,exponent]
  have : 0 < force k := by linarith
  positivity

namespace Channel
variable {α : Type} (C : α → Channel)
def pinned (J : Finset α) := if active C J then chart C J else chart C ∅
def capacityLog (J : Finset α) := -Real.log (chart C J).innerRadius
def density (J : Finset α) := if active C J then (chart C J).J 1 else 0
def weight (k : ℕ) (J : Finset α) := if active C J then (chart C J).term k else 0
def group (S : Finset α) := S.powerset.filter (active C)

lemma group_mem {S J : Finset α} : J ∈ group C S ↔ J ⊆ S ∧ active C J := by
  simp [group]

lemma pin (J : Finset α) : (pinned C J).Pin := by
  unfold pinned
  split
  next h => exact chart_pin C h
  exact chart_pin C (active_empty C)

lemma pin_domain {J : Finset α} (h : active C J) : (pinned C J).U = inlet C J := by
  simp only [pinned,h,ite_true,chart_domain]

lemma weight_empty (k : ℕ) : weight C k ∅ = 1 := by
  have he := (chart_domain C ∅).trans (inlet_empty C)
  have hp := chart_pin C (active_empty C)
  simp [weight,active_empty,Atlas.term,hp.center.whole he,(hp.site.identity hp he).2]

lemma capacity_empty : capacityLog C ∅ = 0 := by
  simp [capacityLog,(chart_center C ∅).whole ((chart_domain C ∅).trans (inlet_empty C))]

lemma density_empty : density C ∅ = 1 := by
  have he := (chart_domain C ∅).trans (inlet_empty C)
  have hp := chart_pin C (active_empty C)
  simp [density,active_empty,(hp.site.identity hp he).2]

def single (S : Finset α) : Single α where
  A := pinned C
  T := group C S
  pin := pin C
  empty := (group_mem C).mpr ⟨Finset.empty_subset _,active_empty C⟩
  whole := (pin_domain C (active_empty C)).trans (inlet_empty C)
  links := by
    intro J hJ i hi
    obtain ⟨hs,ha⟩ := (group_mem C).mp hJ
    have h := Finset.singleton_subset_iff.mpr hi
    exact (group_mem C).mpr ⟨h.trans hs,active_mono C h ha⟩
  cover := by
    intro J hJ i hi
    have h := Finset.singleton_subset_iff.mpr hi
    have ha := ((group_mem C).mp hJ).2
    rw [pin_domain C ha,pin_domain C (active_mono C h ha)]
    exact inlet_mono C h
  sat := by
    intro J hJ hc
    have hi := fun i hi => (group_mem C).mp (hJ i hi)
    have hs : J ⊆ S := fun i h => Finset.singleton_subset_iff.mp (hi i h).1
    have hsub : joint (pinned C) J ⊆ inlet C J := by
      apply connectedComponentIn_mono
      intro z hz
      refine ⟨hz.1,fun hw => ?_⟩
      obtain ⟨i,h,hz'⟩ := (wall_mem C).mp hw
      have hit := hz.2 i h
      rw [pin_domain C (hi i h).2] at hit
      exact (inlet_sub C {i} hit).2 ((wall_mem C).mpr ⟨i,Finset.mem_singleton_self _,hz'⟩)
    have ha : active C J := closure_mono hsub hc
    exact ⟨(group_mem C).mpr ⟨hs,ha⟩,(pin_domain C ha).symm ▸ hsub⟩

variable [Fintype α] {k : ℕ}
lemma weight_sign (hk : 4 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 6) (S : Finset α) :
    0 ≤ alt (weight C k) S := by
  have h := (single C S).signed hk hk'
  change 0 ≤ ∑ J ∈ S.powerset.filter (active C), parity J * (pinned C J).term k at h
  rw [Finset.sum_filter] at h
  refine h.trans_eq (Finset.sum_congr rfl fun J _ => ?_)
  by_cases ha : active C J <;> simp [weight,pinned,ha]

lemma density_sign (hk : 4 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 6)
    (hd : ∀ K ≠ Finset.univ, 0 ≤ atom (capacityLog C) K) :
    1 - Real.exp (-rate k * atom (capacityLog C) ∅) ≤
      alt (fun I => (density C I)^k) Finset.univ := by
  have ht := transfer (weight C k) (capacityLog C) (rate k) (weight_sign C hk hk')
    (weight_empty C k) (capacity_empty C) (rate_pos hk hk').le hd
  have hn : k ≠ 0 := by rintro rfl; norm_num at hk
  refine ht.trans_eq (congrArg (alt · Finset.univ) (funext fun J => ?_))
  by_cases ha : active C J
  · rw [weight,density,ite_eq_left ha,ite_eq_left ha,Atlas.term,capacityLog,mul_neg,
      mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  simp [density,weight,ha,hn]

end Channel
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The regular part of the Green function with pole at zero. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open LandingHarmonicLaw Real

namespace Atlas
variable (A : Atlas)
def ratio (z : ℂ) := if z ∈ A.U then dslope A.inn 0 z else z⁻¹
def offset (z : ℂ) := -log ‖A.ratio z‖
def green (z : ℂ) := A.offset z - log ‖z‖
def magnitude (z : ℂ) := if z ∈ A.U then ‖A.inn z‖ else 1

lemma green_out {z : ℂ} (hz : z ∉ A.U) : A.green z = 0 := by
  simp [green,offset,ratio,hz]

lemma magnitude_at_exit {x : ℂ} (hx : x ∉ A.U) : Tendsto A.magnitude (𝓝 x) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hs : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball hr
    have hc := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn
      (A.dOut.continuousOn.mono hs)
    have he : x ∉ A.out '' closedBall 0 r := fun h => hx (A.outTo.image_subset (image_mono hs h))
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds he] with z hz
    rw [magnitude]
    split
    next h =>
      exact lt_of_not_ge fun hh => hz ⟨_,mem_closedBall.mpr (by rwa [dist_zero_right]),A.right z h⟩
    exact hr
  intro r hr
  apply Eventually.of_forall
  intro z
  rw [magnitude]
  split
  next h => exact (in_disk.mp (A.inTo h)).trans hr
  exact hr

variable {A : Atlas} {z : ℂ}
namespace Centered
variable (h : A.Centered)
include h
lemma ratio_ne (z : ℂ) : A.ratio z ≠ 0 := by
  have hz : z = 0 → z ∈ A.U := fun e => e.symm ▸ h.zero
  rw [ratio]
  split
  next hu =>
    by_cases he : z = 0
    · rw [he,dslope_same]
      exact norm_ne_zero_iff.mp (lt_of_lt_of_le zero_lt_one h.rad_ge).ne'
    rw [dslope_of_ne _ he,slope_def_field,h.atZero,sub_zero,sub_zero]
    exact div_ne_zero (fun hh => he (A.in_inj hu h.zero (hh.trans h.atZero.symm))) he
  next hu => exact inv_ne_zero (fun e => hu (hz e))

lemma offset_zero : A.offset 0 = -log A.innerRadius := by
  rw [offset,ratio,ite_eq_left h.zero,dslope_same,innerRadius]

lemma green_zero : A.green 0 = -log A.innerRadius := by simp [green,h.offset_zero]

lemma green_formula (hz : z ≠ 0) : A.green z = -log (A.magnitude z) := by
  by_cases hu : z ∈ A.U
  · have hn : A.inn z ≠ 0 := fun hh => hz (A.in_inj hu h.zero (hh.trans h.atZero.symm))
    rw [green,offset,magnitude,ratio,ite_eq_left hu,ite_eq_left hu,dslope_of_ne _ hz,
      slope_def_field,h.atZero,sub_zero,sub_zero,norm_div,
      log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hz)]
    ring
  simp [A.green_out hu,magnitude,hu]

lemma green_nonneg (hz : z ≠ 0) : 0 ≤ A.green z := by
  rw [h.green_formula hz,magnitude]
  split
  next hu => exact neg_nonneg.mpr (log_nonpos (norm_nonneg _) (in_disk.mp (A.inTo hu)).le)
  simp

lemma ratio_diff {V : Set ℂ} (ho : IsOpen V) (he : A.U = connectedComponentIn V 0) :
    DifferentiableOn ℂ A.ratio V := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  by_cases hu : x ∈ A.U
  · have hd := (Complex.differentiableOn_dslope (A.op.mem_nhds h.zero)).mpr A.dIn
    apply (hd.differentiableAt (A.op.mem_nhds hu)).congr_of_eventuallyEq
    filter_upwards [A.op.mem_nhds hu] with w hw
    rw [ratio,ite_eq_left hw]
  have hn : x ≠ 0 := fun e => hu (e.symm ▸ h.zero)
  apply (differentiableAt_id.inv hn).congr_of_eventuallyEq
  filter_upwards [ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)] with w hw
  have hw' : w ∉ A.U := by
    rw [he] at hu ⊢
    intro hm
    rw [connectedComponentIn_eq hm,← connectedComponentIn_eq hw] at hu
    exact hu (mem_connectedComponentIn hx)
  simp [ratio,hw']

lemma offset_harmonic {V : Set ℂ} (ho : IsOpen V) (he : A.U = connectedComponentIn V 0) :
    IsHarmonicOn A.offset V := by
  have hg := isHarmonicOn_comp_holo (isHarmonicOn_log_norm_sub 0) ho
    (h.ratio_diff ho he) (fun z _ => h.ratio_ne z)
  unfold offset
  simpa only [sub_zero,zero_sub] using isHarmonicOn_sub (isHarmonicOn_const 0 ho) hg

lemma offset_cont {V : Set ℂ} (ho : IsOpen V) (he : A.U = connectedComponentIn V 0) :
    Continuous A.offset := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ A.U
  · have hv : x ∈ V := connectedComponentIn_subset _ _ (he ▸ hx)
    exact (isHarmonicOn_continuousOn (h.offset_harmonic ho he)).continuousAt (ho.mem_nhds hv)
  have hn : x ≠ 0 := fun e => hx (e.symm ▸ h.zero)
  have ht := (((A.magnitude_at_exit hx).log one_ne_zero).neg).add
    (tendsto_id.norm.log (norm_ne_zero_iff.mpr hn))
  have hh : A.offset x = log ‖x‖ := sub_eq_zero.mp (A.green_out hx)
  rw [log_one,neg_zero,zero_add,← hh] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_nhds hn] with w hw
  rw [← h.green_formula hw,green,id_eq,sub_add_cancel]

end Centered
end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Mixed Green differences. On a channel its index can be deleted from
the hit list. The maximum principle propagates positivity from these data. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open LandingHarmonicLaw Real

lemma harmonic_sum {ι : Type} {V : Set ℂ} (ho : IsOpen V) (f : ι → ℂ → ℝ) (S : Finset ι)
    (h : ∀ i ∈ S, IsHarmonicOn (f i) V) : IsHarmonicOn (fun z => ∑ i ∈ S, f i z) V := by
  induction S using Finset.induction_on with
  | empty => simpa using isHarmonicOn_const 0 ho
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact isHarmonicOn_add (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma harmonic_compare {V : Set ℂ} (ho : IsOpen V) (hb : Bornology.IsBounded V)
    {f g : ℂ → ℝ} (hf : IsHarmonicOn f V) (hg : IsHarmonicOn g V)
    (h : ∀ x ∈ frontier V, ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[V] x, f y ≤ g y + ε) :
    ∀ x ∈ V, f x ≤ g x := by
  have hm : ∀ z ∈ V, f z - g z ≤ 0 := by
    apply max_principle_harmonic_limsup ho hb (isHarmonicOn_sub hf hg)
    intro x hx ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (h x hx ε hε))
    exact ⟨δ,hδ,fun y hy h' => by linarith [hd h' hy]⟩
  exact fun x hx => sub_nonpos.mp (hm x hx)

namespace Channel
variable {α : Type} [DecidableEq α] (C : α → Channel)

def mixed (K J : Finset α) (z : ℂ) := diffSet (fun I => (chart C I).green z) K J

lemma mixed_zero (K J : Finset α) : mixed C K J 0 = diffSet (capacityLog C) K J := by
  simp only [mixed,fun I => (chart_center C I).green_zero]
  rfl

lemma mixed_regular (K : Finset α) {J : Finset α} (hj : J.Nonempty) :
    mixed C K J = fun z => ∑ I ∈ J.powerset, parity I * (chart C (K ∪ I)).offset z := by
  funext z
  have h := diff_const (log ‖z‖) K hj
  unfold diffSet at h
  simp only [mixed,diffSet,Atlas.green,mul_sub,Finset.sum_sub_distrib,h,sub_zero]

lemma mixed_cont (K : Finset α) {J : Finset α} (hj : J.Nonempty) :
    Continuous (mixed C K J) := by
  rw [mixed_regular C K hj]
  apply continuous_finsetSum
  intro I _
  exact continuous_const.mul ((chart_center C _).offset_cont (water_open C _ 1) (chart_domain C _))

lemma mixed_harmonic (K : Finset α) {J : Finset α} (hj : J.Nonempty) :
    IsHarmonicOn (mixed C K J) (water C (K ∪ J) 1) := by
  rw [mixed_regular C K hj]
  apply harmonic_sum (water_open C _ _) (fun I z => parity I * (chart C (K ∪ I)).offset z)
  intro I hI
  exact isHarmonicOn_const_mul _ (isHarmonicOn_mono
    ((chart_center C _).offset_harmonic (water_open C _ 1) (chart_domain C _))
    (water_open C _ _) (water_mono C (Finset.union_subset_union
      (Finset.Subset.refl _) (Finset.mem_powerset.mp hI)) le_rfl))

lemma mixed_hit {i : α} {z : ℂ} (hz : z ∈ (C i).K) (K : Finset α)
    {J : Finset α} (hi : i ∈ J) : mixed C K J z = mixed C K (J.erase i) z := by
  apply diff_hit _ K hi
  intro I hI
  apply Atlas.green_out
  rw [chart_domain]
  exact fun h => (inlet_sub C _ h).2 ((wall_mem C).mpr ⟨i,hI,hz⟩)

lemma mixed_out {K : Finset α} (J : Finset α) {z : ℂ} (hz : z ∉ water C K 1) :
    mixed C K J z = 0 := by
  apply Finset.sum_eq_zero
  intro I _
  refine mul_eq_zero_of_right _ (Atlas.green_out _ ?_)
  rw [chart_domain]
  exact fun h => hz (water_mono C Finset.subset_union_left le_rfl (inlet_sub C _ h))

lemma mixed_nonneg (K J : Finset α) (z : ℂ) (hn : z ≠ 0 ∨ J.Nonempty) :
    0 ≤ mixed C K J z := by
  induction J using Finset.strongInductionOn generalizing z with
  | _ J ih =>
  by_cases hj : J.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hj,mixed,diff_empty]
    exact (chart_center C _).green_nonneg (hn.resolve_right hj)
  have hg : ∀ x ∉ water C (K ∪ J) 1, 0 ≤ mixed C K J x := by
    intro x hx
    by_cases hx' : x ∈ water C K 1
    · have hw : x ∈ wall C (K ∪ J) := by by_contra h; exact hx ⟨hx'.1,h⟩
      obtain ⟨i,hi,hh⟩ := (wall_mem C).mp hw
      have hi' := (Finset.mem_union.mp hi).resolve_left fun hit =>
        hx'.2 ((wall_mem C).mpr ⟨i,hit,hh⟩)
      rw [mixed_hit C hh K hi']
      exact ih _ (Finset.erase_ssubset hi') x (Or.inl fun e => (C i).zero (e ▸ hh))
    rw [mixed_out C J hx']
  by_cases hz : z ∈ water C (K ∪ J) 1
  · have ho := water_open C (K ∪ J) 1
    refine harmonic_compare ho (isBounded_ball.subset sdiff_subset)
      (isHarmonicOn_const 0 ho) (mixed_harmonic C K hj) ?_ z hz
    intro x hx ε hε
    have hv := hg x (fun h => hx.2 (ho.interior_eq.symm ▸ h))
    have hh := ((mixed_cont C K hj).tendsto x).eventually
      (lt_mem_nhds (show -ε < mixed C K J x by linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hh] with y hy
    change -ε < mixed C K J y at hy
    linarith
  exact hg z hz

lemma capacity_sign [Fintype α] (K : Finset α) (hk : K ≠ Finset.univ) :
    0 ≤ atom (capacityLog C) K := by
  rw [atom,← mixed_zero]
  exact mixed_nonneg C _ _ 0 (Or.inr (Finset.sdiff_nonempty.mpr
    fun h => hk (Finset.Subset.antisymm (Finset.subset_univ _) h)))

end Channel
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! A simultaneous first contact event, localized inside a smaller ball. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw

lemma has_circle {S : Set ℂ} {R : ℝ} (hr : 0 < R) (h : sphere (0:ℂ) R ⊆ S) :
    ¬ S.Subsingleton := by
  have ha : (R:ℂ) ∈ sphere (0:ℂ) R := by simp [abs_of_pos hr]
  have hb : -(R:ℂ) ∈ sphere (0:ℂ) R := by simp [abs_of_pos hr]
  intro hs
  have h' := congrArg Complex.re (hs (h ha) (h hb))
  simp at h'
  linarith

variable {P : Measure F} [IsProbabilityMeasure P]
lemma landing_zero (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {S G : Set ℂ} (hc : IsCompact S) (hh : IsConnected S) (hn : ¬ S.Subsingleton)
    {q : ℂ} (hq : q ∈ S) (he : q ∉ closure G) :
    Tendsto (fun z => (P.prod P).real (landingInOpen S G z)) (𝓝 q) (𝓝 0) := by
  let H := (closure G)ᶜ
  have ho : IsOpen H := isClosed_closure.isOpen_compl
  have ht := probReal_landingInOpen_tendsto_one hB hc hh hn ho hq he
  have hh' := ht.const_sub 1
  rw [sub_self] at hh'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh'
    (fun _ => measureReal_nonneg) ?_
  intro z
  have hm : MeasurableSet (landingInOpen S H z) :=
    (measurableSet_landingInOpen hc.isClosed ho).preimage
      ((measurable_const (a := z)).prodMk (measurable_id (α := Ω)))
  dsimp only
  rw [← probReal_compl_eq_one_sub hm]
  exact measureReal_mono fun _ hg h => h.2 (subset_closure hg.2)

namespace Channel
variable {α : Type} (C : α → Channel) {R s : ℝ}

def deep (B : Channel) (s : ℝ) := ∃ z ∈ B.K, ‖z‖ ≤ s
def stop (B : Channel) (R : ℝ) := sphere (0:ℂ) R ∪ B.K
def sweep (J : Finset α) (R : ℝ) (z : ℂ) : Set Ω :=
  {f | ∀ i ∈ J, f ∈ landingInOpen ((C i).stop R) (ball 0 (R/2)) z}

lemma stop_compact (B : Channel) (R : ℝ) : IsCompact (B.stop R) :=
  (isCompact_sphere _ _).union B.compact

lemma stop_conn {B : Channel} (hs : B.deep s) (ht : s ≤ R) (hr : R ≤ 1) (hr' : 0 < R) :
    IsConnected (B.stop R) := by
  obtain ⟨x,hx,hx'⟩ := hs
  obtain ⟨y,hy,hy'⟩ := B.reaches
  obtain ⟨z,hz,hz'⟩ := B.conn.isPreconnected.intermediate_value hx hy' continuous_norm.continuousOn
    (show R ∈ Icc ‖x‖ ‖y‖ from ⟨hx'.trans ht,hr.trans_eq (on_circ.mp hy).symm⟩)
  exact IsConnected.union ⟨z,mem_sphere.mpr (by rwa [dist_zero_right]),hz⟩
    (isConnected_sphere (by simp) _ hr'.le) B.conn

lemma sweep_mono {I J : Finset α} (h : I ⊆ J) (R : ℝ) (z : ℂ) :
    sweep C J R z ⊆ sweep C I R z :=
  fun _ hf i hi => hf i (h hi)

lemma sweep_joint (J : Finset α) (R : ℝ) :
    MeasurableSet {p : ℂ × Ω | p.2 ∈ sweep C J R p.1} := by
  rw [show {p : ℂ × Ω | p.2 ∈ sweep C J R p.1} =
      ⋂ i ∈ J, {p : ℂ × Ω | p.2 ∈ landingInOpen ((C i).stop R) (ball 0 (R/2)) p.1}
      by ext; simp [sweep]]
  exact MeasurableSet.biInter J.countable_toSet fun i _ =>
    measurableSet_landingInOpen ((C i).stop_compact R).isClosed isOpen_ball

lemma sweep_harmonic (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (J : Finset α) (R : ℝ) :
    IsHarmonicOn (fun z => (P.prod P).real (sweep C J R z)) (water C J R) := by
  have ho := water_open C J R
  refine isHarmonicOn_of_exitProb hB ho (sweep C J R)
    ((ho.measurableSet.preimage measurable_fst).inter (sweep_joint C J R)) ?_
  intro z _ r _ hb t f ht
  simp only [sweep,mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun hi =>
    landingInOpen_local ((C i).stop_compact R).isClosed isOpen_ball ?_
  intro u hu hw
  have hv := hb (ht u hu)
  rcases hw with h|h
  · exact (mem_ball.mp hv.1).ne (mem_sphere.mp h)
  exact hv.2 ((wall_mem C).mpr ⟨i,hi,h⟩)

lemma sweep_exit (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : ∀ i, (C i).deep s) (ht : s ≤ R) (hr : R ≤ 1) (hr' : 0 < R)
    {J : Finset α} (hj : J.Nonempty) {q : ℂ} (hq : q ∈ sphere (0:ℂ) R) :
    Tendsto (fun z => (P.prod P).real (sweep C J R z)) (𝓝 q) (𝓝 0) := by
  obtain ⟨i,hi⟩ := hj
  have he : q ∉ closure (ball (0:ℂ) (R/2)) := fun h => by
    have : dist q 0 ≤ R/2 := mem_closedBall.mp (closure_ball_subset_closedBall h)
    linarith [mem_sphere.mp hq]
  have hz := landing_zero hB ((C i).stop_compact R) (stop_conn (hs i) ht hr hr')
    (has_circle hr' subset_union_left) (Or.inl hq) he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => measureReal_nonneg) (fun _ => measureReal_mono fun _ hf => hf i hi)

end Channel
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Comparison with simultaneous hitting by Brownian motion. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw Real

namespace Channel
variable {α : Type} [DecidableEq α] (C : α → Channel)
  {P : Measure F} [IsProbabilityMeasure P] {R s : ℝ}

lemma mixed_base {z : ℂ} (hz : z ∈ disk) (hn : z ≠ 0) :
    mixed C ∅ ∅ z = -log ‖z‖ := by
  have he := (chart_domain C ∅).trans (inlet_empty C)
  have hp := chart_pin C (active_empty C)
  rw [mixed,diff_empty,hp.center.green_formula hn,Atlas.magnitude,
    ite_eq_left (show z ∈ (chart C ∅).U by rwa [he]),hp.ident he hz,id_eq]

lemma mixed_ne (J : Finset α) {z : ℂ} (hz : z ≠ 0) : ContinuousAt (mixed C ∅ J) z := by
  by_cases h : J.Nonempty
  · exact (mixed_cont C ∅ h).continuousAt
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  have he : mixed C ∅ ∅ = fun z => (chart C ∅).offset z - log ‖z‖ := by
    ext z
    rw [mixed,diff_empty,Atlas.green]
  rw [he]
  exact (((chart_center C ∅).offset_cont (water_open C _ 1)
    (chart_domain C _)).continuousAt).sub (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hz))

lemma mixed_ge_sweep (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : ∀ i, (C i).deep s) (ht : s ≤ R) (hr : R ≤ 1) (hr' : 0 < R)
    (J : Finset α) (z : ℂ) (hz : z ∈ ball (0:ℂ) R) (hn : z ≠ 0 ∨ J.Nonempty) :
    -log R * (P.prod P).real (sweep C J R z) ≤ mixed C ∅ J z := by
  have ha : 0 ≤ -log R := neg_nonneg.mpr (log_nonpos hr'.le hr)
  induction J using Finset.strongInductionOn generalizing z with
  | _ J ih =>
  by_cases hj : J.Nonempty
  case neg =>
    have hx := hn.resolve_right hj
    rw [Finset.not_nonempty_iff_eq_empty.mp hj,mixed_base C (ball_subset_ball hr hz) hx]
    apply le_trans (mul_le_of_le_one_right ha measureReal_le_one)
    exact neg_le_neg (log_le_log (norm_pos_iff.mpr hx) (by simpa using (mem_ball.mp hz).le))
  have hh := mixed_cont C ∅ hj
  have hharm : IsHarmonicOn (mixed C ∅ J) (water C J R) := by
    have h := mixed_harmonic C ∅ hj
    rw [Finset.empty_union] at h
    exact isHarmonicOn_mono h (water_open C _ _) (water_mono C Finset.Subset.rfl hr)
  have hcut : ∀ i ∈ J, ∀ x ∈ ball (0:ℂ) R, x ≠ 0 →
      -log R * (P.prod P).real (sweep C J R x) ≤ mixed C ∅ (J.erase i) x :=
    fun i hi x hx hn' => le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
      (sweep_mono C (Finset.erase_subset _ _) _ _)) ha)
      (ih _ (Finset.erase_ssubset hi) x hx (Or.inl hn'))
  by_cases hw : z ∈ wall C J
  · obtain ⟨i,hi,hz'⟩ := (wall_mem C).mp hw
    rw [mixed_hit C hz' ∅ hi]
    exact hcut i hi z hz (fun e => (C i).zero (e ▸ hz'))
  refine harmonic_compare (water_open C J R) (isBounded_ball.subset sdiff_subset)
    (isHarmonicOn_const_mul (-log R) (sweep_harmonic C hB J R)) hharm ?_ z ⟨hz,hw⟩
  intro x hx ε hε
  have hlow := (hh.tendsto x).eventually
    (lt_mem_nhds (show mixed C ∅ J x - ε/2 < mixed C ∅ J x by linarith))
  by_cases hx' : x ∈ wall C J
  · obtain ⟨i,hi,hx''⟩ := (wall_mem C).mp hx'
    have hn' : x ≠ 0 := fun e => (C i).zero (e ▸ hx'')
    have htop := (mixed_ne C (J.erase i) hn').tendsto
    rw [← mixed_hit C hx'' ∅ hi] at htop
    have hu := htop.eventually
      (gt_mem_nhds (show mixed C ∅ J x < mixed C ∅ J x + ε/2 by linarith))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu,
      mem_nhdsWithin_of_mem_nhds hlow,mem_nhdsWithin_of_mem_nhds
        (eventually_ne_nhds hn')] with y hy hu' hl' hyn
    change mixed C ∅ (J.erase i) y < mixed C ∅ J x + ε/2 at hu'
    change mixed C ∅ J x - ε/2 < mixed C ∅ J y at hl'
    exact (hcut i hi y hy.1 hyn).trans (by linarith)
  have hxs : x ∈ sphere (0:ℂ) R := by
    have hc := closure_mono (sdiff_subset : water C J R ⊆ ball (0:ℂ) R) hx.1
    refine mem_sphere.mpr (le_antisymm (mem_closedBall.mp (closure_ball_subset_closedBall hc)) ?_)
    exact le_of_not_gt fun h => hx.2 ((water_open C _ _).interior_eq.symm ▸
      (show x ∈ water C J R from ⟨mem_ball.mpr h,hx'⟩))
  have he := (sweep_exit C hB hs ht hr hr' hj hxs).const_mul (-log R)
  rw [mul_zero] at he
  have hu := he.eventually (gt_mem_nhds (show 0 < ε/2 by linarith))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu] with y hy
  change -log R * (P.prod P).real (sweep C J R y) < ε/2 at hy
  linarith [mixed_nonneg C ∅ J y (Or.inr hj)]

end Channel
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The annular fence is a witness of contact with every channel. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw ContinuousFrontFoundation Real

namespace Channel
variable {α : Type} (C : α → Channel) {R s : ℝ}
  {P : Measure F} [IsProbabilityMeasure P]

lemma success_sweep (hs : ∀ i, (C i).deep s) (hr : R ≤ 1) (hr' : 0 < R) (J : Finset α) :
    success s (R/4) ⊆ sweep C J R 0 := by
  rintro f ⟨t,_,⟨r,hr₁,hf⟩,ht⟩ i _
  obtain ⟨G,hG,hb⟩ := hf ∅
  obtain ⟨x,hx,hx'⟩ := hs i
  obtain ⟨a,ha,ha'⟩ := (C i).reaches
  have h1 : a ∈ diskᶜ := fun h => (in_disk.mp h).ne (on_circ.mp ha)
  have hd := IsConnected.union ⟨a,h1,ha'⟩
    (LandingRiemannMap.isConnected_compl_ball (0:ℂ) zero_lt_one) (C i).conn
  let y : ℂ := (1+|2*r|:ℝ)
  have hy : ‖y‖ = 1+|2*r| := by
    rw [show y = ((1+|2*r|:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hy' : y ∈ diskᶜ := fun h => by linarith [in_disk.mp h,abs_nonneg (2*r)]
  obtain ⟨w,hw,hw'⟩ := hb.2 _ hd.isPreconnected x (Or.inr hx) (hx'.trans hr₁.le)
    y (Or.inl hy') (by linarith [le_abs_self (2*r)])
  obtain ⟨u,hu,rfl⟩ := (hG hw').1
  have hK := hw.resolve_left (fun h => h (in_disk.mpr (by linarith [ht u hu])))
  have hu' : LandingAux.Y 0 f u ∈ (C i).stop R := by simpa [LandingAux.Y] using
    (show X f u ∈ (C i).stop R from Or.inr hK)
  have hit : ∃ v : ℝ, 0 ≤ v ∧ LandingAux.Y 0 f v ∈ (C i).stop R := ⟨u,hu.1,hu'⟩
  have hp := (hitTime_spec ((C i).stop_compact R).isClosed hit).1
  have hle : hitTime ((C i).stop R) 0 f ≤ u :=
    csInf_le ⟨0,fun _ h => h.1⟩ ⟨hu.1,hu'⟩
  refine ⟨hit,?_⟩
  rw [landingPt,LandingAux.Y,zero_add,mem_ball,dist_zero_right]
  exact (ht _ ⟨hp,hle.trans hu.2⟩).trans_lt (by linarith)

variable [Fintype α]
lemma capacity_low [DecidableEq α] (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : ∀ i, (C i).deep s) (ht : s ≤ R) (hr : R ≤ 1) (hr' : 0 < R)
    (hne : (Finset.univ : Finset α).Nonempty) :
    -log R * (P.prod P).real (success s (R/4)) ≤ atom (capacityLog C) ∅ := by
  have hh := mixed_ge_sweep C hB hs ht hr hr' _ 0 (mem_ball_self hr') (Or.inr hne)
  rw [mixed_zero] at hh
  rw [atom,Finset.sdiff_empty]
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (success_sweep C hs hr hr' _))
    (neg_nonneg.mpr (log_nonpos hr'.le hr))) hh

lemma estimate_density {k : ℕ} (hk : 4 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 6)
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hs : ∀ i, (C i).deep s) (ht : s ≤ R) (hr : R ≤ 1) (hr' : 0 < R)
    {η : ℝ} (he : η / rate k ≤ (P.prod P).real (success s (R/4))) :
    1 - R^η ≤ alt (fun I => (density C I)^k) Finset.univ := by
  by_cases h : (Finset.univ : Finset α).Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [alt,parity,density_empty,Real.rpow_nonneg hr'.le]
  refine le_trans (sub_le_sub_left ?_ 1) (density_sign C hk hk' (capacity_sign C))
  have hk0 := rate_pos hk hk'
  have hh := (mul_le_mul_of_nonneg_left he (neg_nonneg.mpr (log_nonpos hr'.le hr))).trans
    (capacity_low C hB hs ht hr hr' h)
  rw [rpow_def_of_pos hr',Real.exp_le_exp]
  refine (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hk0.le)).trans_eq ?_
  field_simp

end Channel

structure DensityEstimate (k : ℕ) (η L : ℝ) : Prop where
  large : 1 ≤ L
  bound : ∀ {α : Type} [Fintype α] (C : α → Channel) (s : ℝ), 0 < s →
    L*s ≤ 1 → (∀ i, (C i).deep s) →
    1 - (L*s)^η ≤ alt (fun I => (Channel.density C I)^k) Finset.univ

lemma density_estimates {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (H : FiniteContactAux.Lock (P.prod P))
    {k : ℕ} (hk : 4 ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 6) {η : ℝ} (he : η < rate k) :
    ∃ L : ℝ, DensityEstimate k η L := by
  obtain ⟨p,hp,hp',hc⟩ := trial_chance hB H
  have h₀ := rate_pos hk hk'
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp')
    (show 1-p < 1 by linarith)
  have hη := (div_lt_one h₀).mpr he
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hη))).exists
  have hle : η / rate k ≤ 1-(1-p)^(n+1) := by
    rw [pow_succ]
    have h1 : (1-p)^n < 1-η / rate k := hn
    linarith [mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hp') n)
      (sub_le_self 1 hp.le)]
  let L := (2:ℝ)^(n+1)*16
  have hL : 1 ≤ L := by
    unfold L
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n+1)]
  refine ⟨L,hL,?_⟩
  intro α _ C s hs hls hd
  refine Channel.estimate_density C hk hk' hB hd (le_mul_of_one_le_left hs.le hL) hls
    (mul_pos (zero_lt_one.trans_le hL) hs) (hle.trans (from_center hB hp hp' hc hs n ?_))
  unfold L
  exact le_of_eq (by ring)

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Lower and upper bounds by the lengths of arcs with limiting boundary values. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open LandingHarmonicLaw Real

def rayPoint (θ : ℝ) := -Complex.exp (Complex.I * θ)
lemma ray_mem (θ : ℝ) : rayPoint θ ∈ circ := by
  rw [on_circ,rayPoint,norm_neg,Complex.norm_exp_I_mul_ofReal]

def radialPoint (r θ : ℝ) := (r:ℂ) * rayPoint θ

lemma radial_mem {r : ℝ} (hr : 0 < r) (hr' : r < 1) (θ : ℝ) :
    radialPoint r θ ∈ disk := by
  rw [in_disk,radialPoint,norm_mul,on_circ.mp (ray_mem _),mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]
  exact hr'

lemma radial_limit (θ : ℝ) : Tendsto (radialPoint · θ) (𝓝[<] (1:ℝ)) (𝓝[disk] (rayPoint θ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht := (Complex.continuous_ofReal.tendsto (1:ℝ)).mul_const (rayPoint θ)
    rw [Complex.ofReal_one,one_mul] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds zero_lt_one)] with r hr hr' using radial_mem hr' hr θ

lemma mass_lower {h : ℂ → ℝ} (hh : IsHarmonicOn h disk)
    (hb : ∀ z ∈ disk, 0 ≤ h z ∧ h z ≤ 1)
    {S : Set ℝ} (hc : IsCompact S) (hs : S ⊆ Icc 0 (2*π))
    (hv : ∀ θ ∈ S, Tendsto h (𝓝[disk] (rayPoint θ)) (𝓝 1)) :
    volume.real S / (2*π) ≤ h 0 := by
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with r h1 h2 using ⟨h1,h2⟩
  have hcont : ∀ᶠ r : ℝ in 𝓝[<] 1, Continuous (fun θ => h (radialPoint r θ)) := by
    filter_upwards [hr] with r hr
    exact (isHarmonicOn_continuousOn hh).comp_continuous
      (by unfold radialPoint rayPoint; fun_prop) (radial_mem hr.1 hr.2)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact
    hc.measure_lt_top⟩
  have ht : Tendsto (fun r : ℝ => ∫ θ in S, h (radialPoint r θ)) (𝓝[<] 1)
      (𝓝 (∫ _ in S, (1:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (hcont.mono fun _ h => h.aestronglyMeasurable) _ (integrable_const 1)
    · filter_upwards [ae_restrict_mem hc.measurableSet] with θ hθ
      exact (hv θ hθ).comp (radial_limit θ)
    filter_upwards [hr] with r hr
    apply Eventually.of_forall
    intro θ
    have he := hb _ (radial_mem hr.1 hr.2 θ)
    rw [Real.norm_eq_abs,abs_of_nonneg he.1]; exact he.2
  simp only [setIntegral_const,smul_eq_mul,mul_one] at ht
  apply le_of_tendsto (ht.div_const (2*π))
  have hn : IsHarmonicOn (fun z => h (-z)) disk :=
    isHarmonicOn_comp_holo hh open_disk (differentiable_id.neg.differentiableOn (𝕜 := ℂ))
      (fun _ h => in_disk.mpr (by rw [norm_neg]; exact in_disk.mp h))
  filter_upwards [hr,hcont] with r hr hc'
  have he := disk_mvp_of_harmonic hn hr.1 hr.2
  rw [neg_zero,intervalIntegral.integral_of_le (by positivity),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at he
  rw [he,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (fun t : ℝ => h (-((r:ℂ)*Complex.exp (Complex.I*t)))) =
    (fun t => h (radialPoint r t)) by ext; simp only [radialPoint,rayPoint,mul_neg]]
  apply setIntegral_mono_set (hc'.continuousOn.integrableOn_compact isCompact_Icc)
  · exact Eventually.of_forall fun θ => (hb _ (radial_mem hr.1 hr.2 θ)).1
  exact Eventually.of_forall fun _ h => hs h

lemma mass_inside {h : ℂ → ℝ} (hh : IsHarmonicOn h disk)
    (hb : ∀ z ∈ disk, 0 ≤ h z ∧ h z ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t < π)
    (hv : ∀ θ : ℝ, |θ-π| ≤ t → Tendsto h (𝓝[disk] (rayPoint θ)) (𝓝 1)) :
    t / π ≤ h 0 := by
  have hs : Icc (π-t) (π+t) ⊆ Icc 0 (2*π) :=
    fun θ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have he := mass_lower hh hb isCompact_Icc hs fun θ h => hv θ
    (abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
  rw [Real.volume_real_Icc,max_eq_left (by linarith)] at he
  exact le_trans (le_of_eq (by field_simp; ring)) he

lemma mass_outside {h : ℂ → ℝ} (hh : IsHarmonicOn h disk)
    (hb : ∀ z ∈ disk, 0 ≤ h z ∧ h z ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht' : t < π)
    (hv : ∀ θ ∈ Icc 0 (2*π), t ≤ |θ-π| → Tendsto h (𝓝[disk] (rayPoint θ)) (𝓝 0)) :
    h 0 ≤ t / π := by
  have hs : Ioo (π-t) (π+t) ⊆ Icc 0 (2*π) :=
    fun θ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have he := mass_lower (isHarmonicOn_sub (isHarmonicOn_const 1 open_disk) hh)
    (fun z hz => ⟨sub_nonneg.mpr (hb z hz).2,sub_le_self _ (hb z hz).1⟩)
    (show IsCompact (Icc 0 (2*π) \ Ioo (π-t) (π+t)) from isCompact_Icc.diff isOpen_Ioo)
    sdiff_subset (by
      intro θ hθ
      have hn : t ≤ |θ-π| := by
        by_contra! hh'
        obtain ⟨h1,h2⟩ := abs_lt.mp hh'
        exact hθ.2 ⟨by linarith,by linarith⟩
      simpa using (hv θ hθ.1 hn).const_sub 1)
  rw [measureReal_sdiff hs measurableSet_Ioo (isCompact_Icc.measure_lt_top.ne),Real.volume_real_Icc,Real.volume_real_Ioo,
    max_eq_left (by linarith [Real.pi_pos]),max_eq_left (by linarith)] at he
  have hp := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at he
  rw [le_div_iff₀ hp]
  linarith

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Uniform comparison of angles and chords at the marked point. -/
open Set Filter Metric
open scoped Topology Classical Real
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open Real

lemma ray_eq (θ : ℝ) : rayPoint θ = Complex.exp (Complex.I * ((θ-π:ℝ):ℂ)) := by
  rw [Complex.ofReal_sub,mul_sub,Complex.exp_sub,mul_comm Complex.I (π:ℂ),
    Complex.exp_pi_mul_I,div_neg,div_one,rayPoint]

lemma ray_chord (θ : ℝ) : dist (rayPoint θ) 1 ≤ |θ-π| := by
  rw [dist_eq_norm_sub,ray_eq,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma ray_chord_lower {θ : ℝ} (hθ : θ ∈ Icc 0 (2*π)) {t : ℝ}
    (ht : 0 ≤ t) (hle : t ≤ |θ-π|) : 2*Real.sin (t/2) ≤ dist (rayPoint θ) 1 := by
  have h₁ : |θ-π| ≤ π := abs_le.mpr ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  have hs := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ t/2 by linarith [pi_pos])
    (show |θ-π|/2 ≤ π/2 by linarith) (by linarith)
  rw [dist_eq_norm_sub,ray_eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left hs zero_le_two)
  rcases le_total π θ with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_abs_self _
  rw [abs_of_nonpos (sub_nonpos.mpr h),neg_div,Real.sin_neg,mul_neg]
  exact neg_le_abs _

lemma chord_lower {b p : ℝ} (hb : 0 < b) (hp : p < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc 0 (2*π), b*t ≤ |θ-π| → p*t < dist (rayPoint θ) 1 := by
  have hd : HasDerivAt (fun t : ℝ => 2*Real.sin (b*t/2)) b 0 := by
    have h := ((((hasDerivAt_id' (0:ℝ)).const_mul b).div_const 2).sin).const_mul 2
    simpa [show 2*(b/2) = b by ring] using h
  have hl := hd.tendsto_slope.eventually (lt_mem_nhds hp)
  filter_upwards [hl.filter_mono (nhdsGT_le_nhdsNE 0),self_mem_nhdsWithin] with t h h0
  intro θ hθ ht
  refine lt_of_lt_of_le ?_ (ray_chord_lower hθ (mul_nonneg hb.le (le_of_lt h0)) ht)
  rw [← lt_div_iff₀ (show 0 < t from h0)]
  simpa [slope_def_field] using h

lemma cap_lipschitz {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 1)
    (h1 : f 1 = 1) {b : ℝ} (hb : ‖deriv f 1‖ < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z : ℂ, dist z 1 ≤ t → dist (f z) 1 < b*t := by
  have he := hf.hasDerivAt.tendsto_slope.norm.eventually (gt_mem_nhds hb)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  have hb' := (norm_nonneg _).trans_lt hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hr)] with t h0 ht
  intro z hz
  by_cases heq : z = 1
  · rw [heq,h1,dist_self]; exact mul_pos hb' h0
  have hd : ‖slope f 1 z‖ < b := hh (hz.trans_lt ht) heq
  rw [slope_def_field,h1,norm_div,← dist_eq_norm_sub,← dist_eq_norm_sub,
    div_lt_iff₀ (dist_pos.mpr heq)] at hd
  exact hd.trans_le (mul_le_mul_of_nonneg_left hz hb'.le)

lemma small_multiple {b : ℝ} (hb : 0 < b) : Tendsto (fun t : ℝ => b*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).const_mul b
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with _ ht using mul_pos hb ht

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Landing at a marked exit after conformal uniformization.
The physical scale and rotation are included in the map. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw Real

namespace Channel
variable {α : Type} (C : α → Channel) (J : Finset α)

def bank (c : ℂ) := (fun z => c*z) '' (circ ∪ wall C J)
def exitAt (c : ℂ) (d : ℝ) (z : ℂ) := landingInOpen (bank C J c) (ball c (‖c‖*d)) z
def exitLaw (P : Measure F) (c : ℂ) (d : ℝ) (w : ℂ) :=
  (P.prod P).real (exitAt C J c d (c*(chart C J).out w))

lemma bank_compact (c : ℂ) : IsCompact (bank C J c) :=
  ((isCompact_sphere _ _).union (wall_compact C J)).image (by fun_prop)

lemma bank_conn (c : ℂ) : IsConnected (bank C J c) :=
  (wall_conn C (isConnected_sphere (by simp) _ zero_le_one) (Subset.refl _) J).image _
    (by fun_prop)

lemma bank_large {c : ℂ} (hc : c ≠ 0) : ¬(bank C J c).Subsingleton := by
  intro h
  exact has_circle zero_lt_one (show sphere (0:ℂ) 1 ⊆ circ ∪ wall C J from subset_union_left)
    (fun _ hz _ hw => mul_left_cancel₀ hc
      (h (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)))

lemma away_bank {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ water C J 1) : c*z ∉ bank C J c := by
  rintro ⟨w,hw,he⟩
  obtain rfl := mul_left_cancel₀ hc he
  exact hw.elim (fun h => (in_disk.mp hz.1).ne (on_circ.mp h)) hz.2

variable {P : Measure F} [IsProbabilityMeasure P] {c : ℂ}

lemma law_bounds (P : Measure F) [IsProbabilityMeasure P] (c : ℂ) (d : ℝ) :
    ∀ w ∈ disk, 0 ≤ exitLaw C J P c d w ∧ exitLaw C J P c d w ≤ 1 :=
  fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩

lemma law_zero (P : Measure F) (c : ℂ) (d : ℝ) :
    exitLaw C J P c d 0 = (P.prod P).real (exitAt C J c d 0) := by
  rw [exitLaw,show (chart C J).out 0 = 0 from chart_center C J,mul_zero]

lemma exit_harmonic (hB : IsBrownianReal (fun t (x : F) => x t) P) (c : ℂ) (d : ℝ) :
    IsHarmonicOn (fun z => (P.prod P).real (exitAt C J c d z)) (bank C J c)ᶜ := by
  have h := (bank_compact C J c).isClosed
  exact isHarmonicOn_of_exitProb hB h.isOpen_compl (exitAt C J c d)
    ((h.measurableSet.compl.preimage measurable_fst).inter
      (measurableSet_landingInOpen h isOpen_ball))
    (fun _ _ _ _ hball _ _ hstay => landingInOpen_local h isOpen_ball fun s hs =>
      hball (hstay s hs))

lemma law_harmonic (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : c ≠ 0) (d : ℝ) :
    IsHarmonicOn (exitLaw C J P c d) disk := by
  apply isHarmonicOn_comp_holo (exit_harmonic C J hB c d) open_disk
    ((chart C J).dOut.const_mul c)
  intro w hw
  have h := (chart C J).outTo hw
  rw [chart_domain] at h
  exact away_bank C J hc (inlet_sub C J h)

lemma exits {y : ℂ} (hy : y ∈ circ) (u : Ultrafilter ℂ) (hu : (u : Filter ℂ) ≤ 𝓝[disk] y) :
    ∃ x ∈ closure (inlet C J), x ∈ circ ∪ wall C J ∧ Tendsto (chart C J).out u (𝓝 x) ∧
      (ContinuousAt (chart C J).reflected x → (chart C J).reflected x = y) := by
  let A := chart C J
  have hid : Tendsto id (u : Filter ℂ) (𝓝 y) :=
    tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  have hd : ∀ᶠ v in (u : Filter ℂ), v ∈ disk := hu self_mem_nhdsWithin
  have he : ∀ᶠ v in (u : Filter ℂ), A.out v ∈ inlet C J := hd.mono fun v hv =>
    chart_domain C J ▸ A.outTo hv
  obtain ⟨x,hx,hx'⟩ := compact_limit (isCompact_closedBall (0:ℂ) 1)
    (he.mono fun _ h => ball_subset_closedBall (inlet_disk C J h) :
      ∀ᶠ v in (u : Filter ℂ), A.out v ∈ closedBall (0:ℂ) 1)
  have hcl : x ∈ closure (inlet C J) := isClosed_closure.mem_of_tendsto hx'
    (he.mono fun _ h => subset_closure h)
  refine ⟨x,hcl,?_,hx',?_⟩
  · by_cases hs : x ∈ circ ∪ wall C J
    · exact hs
    have hxw : x ∈ water C J 1 :=
      ⟨mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hx) (fun h => hs (Or.inl
        (mem_sphere.mpr h)))),fun h => hs (Or.inr h)⟩
    obtain ⟨v,hv,hv'⟩ := (he.and (hx'.eventually
      ((water_open C J 1).connectedComponentIn.eventually_mem (mem_connectedComponentIn hxw)))).exists
    have hxu : x ∈ A.U := by
      rw [show A.U = inlet C J from chart_domain C J,inlet,connectedComponentIn_eq hv,
        ← connectedComponentIn_eq hv']
      exact mem_connectedComponentIn hxw
    have ht : Tendsto id (u : Filter ℂ) (𝓝 (A.inn x)) :=
      ((A.in_diff hxu).continuousAt.tendsto.comp hx').congr' (hd.mono fun w hw => A.left w hw)
    exact ((in_disk.mp (A.inTo hxu)).ne
      ((congrArg norm (tendsto_nhds_unique ht hid)).trans (on_circ.mp hy))).elim
  intro h
  refine tendsto_nhds_unique ?_ hid
  apply (h.tendsto.comp hx').congr'
  filter_upwards [hd] with w hw
  rw [Function.comp_apply,A.refl_in (A.outTo hw),A.left w hw,id_eq]

lemma scale_dist (c x : ℂ) : dist (c*x) c = ‖c‖*dist x 1 := by
  rw [dist_eq_norm_sub,dist_eq_norm_sub,← norm_mul,mul_sub,mul_one]

lemma law_one (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : c ≠ 0)
    {d : ℝ} {y : ℂ} (hy : y ∈ circ)
    (h : ContinuousAt (chart C J).full y) (he : dist ((chart C J).full y) 1 < d) :
    Tendsto (exitLaw C J P c d) (𝓝[disk] y) (𝓝 1) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨x,_,hx,ht,_⟩ := exits C J hy u hu
  have hy' : (chart C J).full y = x := by
    refine tendsto_nhds_unique ?_ ht
    apply (h.tendsto.mono_left (hu.trans nhdsWithin_le_nhds)).congr'
    exact (show ∀ᶠ z in (u : Filter ℂ), z ∈ disk from hu self_mem_nhdsWithin).mono
      fun _ hz => (chart C J).full_in hz
  rw [hy'] at he
  have ha : c*x ∈ ball c (‖c‖*d) := mem_ball.mpr ((scale_dist c x).trans_lt
    (mul_lt_mul_of_pos_left he (norm_pos_iff.mpr hc)))
  exact (probReal_landingInOpen_tendsto_one hB (bank_compact C J c) (bank_conn C J c)
    (bank_large C J hc) isOpen_ball (mem_image_of_mem _ hx) ha).comp (ht.const_mul c)

lemma law_none (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : c ≠ 0)
    {d : ℝ} {y : ℂ} (hy : y ∈ circ)
    (he : ∀ x ∈ closure (inlet C J), dist x 1 ≤ d →
      (ContinuousAt (chart C J).reflected x → (chart C J).reflected x = y) → False) :
    Tendsto (exitLaw C J P c d) (𝓝[disk] y) (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨x,hcl,hx,ht,href⟩ := exits C J hy u hu
  have ha : c*x ∉ closure (ball c (‖c‖*d)) := by
    intro h
    have hd := mem_closedBall.mp (closure_ball_subset_closedBall h)
    rw [scale_dist] at hd
    exact he x hcl (le_of_mul_le_mul_left hd (norm_pos_iff.mpr hc)) href
  exact (landing_zero hB (bank_compact C J c) (bank_conn C J c) (bank_large C J hc)
    (mem_image_of_mem _ hx) ha).comp (ht.const_mul c)

end Channel
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! The boundary derivative is the normalized mass of a shrinking exit arc. -/
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology Classical NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open ExcursionsBrownianBase LandingAux LandingHarmonicLaw Real

lemma near_cap {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (1:ℂ), p z) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z : ℂ, dist z 1 ≤ d → p z := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with d hd
  exact fun z h => hh (h.trans_lt hd)

lemma short_angle {b : ℝ} (hb : 0 < b) : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < b*d ∧ b*d < π := by
  apply (small_multiple hb).eventually (p := fun r => 0 < r ∧ r < π)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)]
    with _ h h' using ⟨h,h'⟩

namespace Channel
variable {α : Type} (C : α → Channel) (J : Finset α)
  {P : Measure F} [IsProbabilityMeasure P] {c : ℂ}

lemma density_nonneg : 0 ≤ density C J := by
  unfold density Atlas.J
  split <;> positivity

lemma exit_lower (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : c ≠ 0)
    {a : ℝ} (ha : 0 < a) (ha' : a < density C J) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, a*d/π ≤ (P.prod P).real (exitAt C J c d 0) := by
  let A := chart C J
  have hj : active C J := by
    by_contra hn
    rw [density,ite_eq_right hn] at ha'
    linarith
  have hp := chart_pin C hj
  rw [density,ite_eq_left hj] at ha'
  have h1 : A.full 1 = 1 := by rw [← hp.tip,hp.site.full hp.center,hp.tip]
  have hd : AnalyticAt ℂ A.full 1 := by
    have h := (hp.site.clear hp.center).hol hp.center hp.site.image
    rwa [hp.tip] at h
  have he := hp.site.reciprocal hp.center
  rw [hp.tip] at he
  have hlt : ‖deriv A.full 1‖ < 1 / a := by
    have hv : 0 < ‖deriv A.full 1‖ :=
      lt_of_le_of_ne (norm_nonneg _) (left_ne_zero_of_mul (he.trans_ne one_ne_zero)).symm
    exact (lt_div_iff₀ ha).mpr ((mul_lt_mul_of_pos_left ha' hv).trans_eq he)
  have hv : ∀ᶠ z in 𝓝 (1:ℂ), ContinuousAt A.full z :=
    hd.eventually_analyticAt.mono fun _ h => h.continuousAt
  have hu := (small_multiple ha).eventually (near_cap hv)
  have ht := (small_multiple ha).eventually (cap_lipschitz hd.differentiableAt h1 hlt)
  filter_upwards [short_angle ha,hu,ht] with d h h' h''
  rw [← law_zero]
  apply mass_inside (law_harmonic C J hB hc d) (law_bounds C J P c d) h.1 h.2
  intro θ hθ
  have hy := (ray_chord θ).trans hθ
  refine law_one C J hB hc (ray_mem _) (h' _ hy) ((h'' _ hy).trans_eq ?_)
  field_simp

lemma exit_upper (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : c ≠ 0)
    {b : ℝ} (hb : density C J < b) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, (P.prod P).real (exitAt C J c d 0) ≤ b*d/π := by
  have hb' := (density_nonneg C J).trans_lt hb
  have hlim : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ θ ∈ Icc 0 (2*π), b*d ≤ |θ-π| →
      Tendsto (exitLaw C J P c d) (𝓝[disk] (rayPoint θ)) (𝓝 0) := by
    by_cases hj : active C J
    · obtain ⟨p,hp,hp'⟩ := exists_between hb
      rw [density,ite_eq_left hj] at hp
      have ht := chart_pin C hj
      have hv : ∀ᶠ z in 𝓝 (1:ℂ), ContinuousAt (chart C J).reflected z :=
        (ht.site.local_chart ht.center).1.eventually_analyticAt.mono fun _ h => h.continuousAt
      filter_upwards [near_cap hv,cap_lipschitz ht.site.diff ht.tip hp,
        chord_lower hb' hp'] with d h h' h''
      intro θ hθ hθ'
      apply law_none C J hB hc (ray_mem θ)
      intro x _ hx hh
      exact (h' x hx).not_ge ((hh (h x hx)).symm ▸ (h'' θ hθ hθ').le)
    have hm := near_cap (p := fun x => x ∉ closure (inlet C J))
      (isClosed_closure.isOpen_compl.eventually_mem hj)
    filter_upwards [hm] with d hd
    intro θ _ _
    exact law_none C J hB hc (ray_mem θ) fun x hx h _ => hd x h hx
  filter_upwards [short_angle hb',hlim] with d hd h
  rw [← law_zero]
  exact mass_outside (law_harmonic C J hB hc d) (law_bounds C J P c d) hd.1 hd.2 h

lemma exit_density (hB : IsBrownianReal (fun t (x : F) => x t) P) (hc : c ≠ 0) :
    Tendsto (fun d => (P.prod P).real (exitAt C J c d 0) / (d/π))
      (𝓝[>] (0:ℝ)) (𝓝 (density C J)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha' : a < 0
    · filter_upwards [self_mem_nhdsWithin] with d hd using
        ha'.trans_le (div_nonneg measureReal_nonneg (div_nonneg (le_of_lt hd) pi_pos.le))
    obtain ⟨p,hp,hp'⟩ := exists_between ha
    filter_upwards [self_mem_nhdsWithin,exit_lower C J hB hc ((not_lt.mp ha').trans_lt hp) hp']
      with d hd h
    exact hp.trans_le ((le_div_iff₀ (div_pos (show 0 < d from hd) pi_pos)).mpr
      (by rwa [← mul_div_assoc]))
  intro b hb
  obtain ⟨p,hp,hp'⟩ := exists_between hb
  filter_upwards [self_mem_nhdsWithin,exit_upper C J hB hc hp] with d hd h
  exact lt_of_le_of_lt ((div_le_iff₀ (div_pos (show 0 < d from hd) pi_pos)).mpr
    (by rwa [← mul_div_assoc])) hp'

end Channel
end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Comparison for nonnegative harmonic functions on a disk.
We use the Herglotz integral and the boundary limit from HarmonicLawCore. -/
open Set Filter Metric Complex
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open LandingHarmonicLaw

lemma harmonic_equal {U : Set ℂ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {f g : ℂ → ℝ} (hf : IsHarmonicOn f U) (hg : IsHarmonicOn g U)
    (h : ∀ x ∈ frontier U, Tendsto (fun z => f z - g z) (𝓝[U] x) (𝓝 0)) :
    EqOn f g U := by
  have he : ∀ x ∈ frontier U, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝[U] x, f y ≤ g y + ε ∧ g y ≤ f y + ε := by
    intro x hx ε hε
    filter_upwards [(h x hx).eventually (gt_mem_nhds hε),
      (h x hx).eventually (lt_mem_nhds (neg_lt_zero.mpr hε))] with y h1 h2
    change f y - g y < ε at h1
    change -ε < f y - g y at h2
    constructor <;> linarith
  exact fun y hy => le_antisymm
    (harmonic_compare ho hb hf hg (fun x hx ε hε => (he x hx ε hε).mono fun _ h => h.1) y hy)
    (harmonic_compare ho hb hg hf (fun x hx ε hε => (he x hx ε hε).mono fun _ h => h.2) y hy)

lemma poisson_value {U : Set ℂ} {h : ℂ → ℝ} (hh : IsHarmonicOn h U)
    {r : ℝ} (hr : 0 < r) (hs : closedBall (0:ℂ) r ⊆ U) {w : ℂ} (hw : w ∈ ball (0:ℂ) r) :
    h w = Real.circleAverage (poissonKernel 0 w • h) 0 r := by
  let H (z : ℂ) := Real.circleAverage (fun ζ => herglotzRieszKernel 0 z ζ • (h ζ : ℂ)) 0 r
  have hc := (isHarmonicOn_continuousOn hh).mono (sphere_subset_closedBall.trans hs)
  have hi := (Complex.continuous_ofReal.comp_continuousOn hc).circleIntegrable hr.le
  have hn : ∀ z ∈ ball (0:ℂ) r, z ∉ sphere (0:ℂ) |r| := by
    intro z hz h
    rw [abs_of_pos hr] at h
    exact (mem_ball.mp hz).ne (mem_sphere.mp h)
  have hd : DifferentiableOn ℂ H (ball 0 r) :=
    (differentiableOn_circleAverage_herglotzRieszKernel_smul hi).mono (fun z hz => hn z hz)
  have he : ∀ z ∈ ball (0:ℂ) r, (H z).re = Real.circleAverage (poissonKernel 0 z • h) 0 r := by
    intro z hz
    unfold H
    rw [
      re_circleAverage_herglotzRieszKernel_smul (hc.circleIntegrable hr.le) (hn z hz)]
    congr 1
    ext
    simp [poissonKernel_eq_re_herglotzRieszKernel]
  rw [← he w hw]
  refine harmonic_equal isOpen_ball isBounded_ball (isHarmonicOn_mono hh isOpen_ball
    (ball_subset_closedBall.trans hs)) (isHarmonicOn_re_of_holo isOpen_ball hd) ?_ hw
  rw [frontier_ball _ hr.ne']
  intro x hx
  have hl := (isHarmonicOn_continuousOn hh).continuousAt
    (hh.1.mem_nhds (hs (sphere_subset_closedBall hx)))
  have ht := (hl.continuousWithinAt (s := ball 0 r)).tendsto.sub
    (poissonIntegral_tendsto_sphere hr hc hx)
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using by rw [he z hz]

set_option maxHeartbeats 800000 in
lemma poisson_bounded {h : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hh : ContinuousOn h (sphere 0 r)) (hp : ∀ z ∈ sphere (0:ℂ) r, 0 ≤ h z)
    {w : ℂ} (hw : ‖w‖ ≤ r/2) :
    Real.circleAverage (poissonKernel 0 w • h) 0 r ≤
      4 * Real.circleAverage (poissonKernel 0 0 • h) 0 r := by
  have hc : ∀ x : ℂ, ‖x‖ ≤ r/2 → CircleIntegrable (poissonKernel 0 x • h) 0 r := by
    intro x hx
    refine ContinuousOn.circleIntegrable hr.le (ContinuousOn.smul ?_ hh)
    rw [show poissonKernel 0 x = fun z => (‖z‖^2-‖x‖^2)/‖z-x‖^2 by
      ext; simp [poissonKernel_def]]
    refine ContinuousOn.div (((continuous_id.norm.pow 2).sub continuous_const).continuousOn)
      (((continuous_id.sub continuous_const).norm.pow 2).continuousOn) ?_
    intro z hz
    have hn : z ≠ x := fun h => by
      subst x
      simp only [mem_sphere,dist_zero_right] at hz
      linarith
    change ‖z-x‖^2 ≠ 0
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
  have h0 := hc 0 (by rw [norm_zero]; positivity)
  rw [← smul_eq_mul,← Real.circleAverage_smul]
  refine Real.circleAverage_mono (hc _ hw) h0.const_smul ?_
  intro z hz
  rw [abs_of_pos hr] at hz
  have he : ‖z‖ = r := by simpa using hz
  have h1 : 0 < ‖z-w‖ := by linarith [norm_sub_norm_le z w]
  have h2 : r/2 ≤ ‖z-w‖ := by linarith [norm_sub_norm_le z w]
  have heq : poissonKernel 0 0 z = 1 := by
    simp [poissonKernel_def,he,hr.ne']
  change poissonKernel 0 w z * h z ≤ 4 * (poissonKernel 0 0 z * h z)
  rw [heq,one_mul]
  apply mul_le_mul_of_nonneg_right _ (hp z hz)
  simp only [poissonKernel_def,sub_zero,he]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w‖]

lemma harnack {U : Set ℂ} {h : ℂ → ℝ} (hh : IsHarmonicOn h U)
    (hp : ∀ z ∈ U, 0 ≤ h z) {x y : ℂ} {r : ℝ}
    (hr : 0 < r) (hs : closedBall x r ⊆ U) (hy : dist y x ≤ r/2) : h y ≤ 4 * h x := by
  let g (w : ℂ) := h (w+x)
  let V := (fun w => w+x) ⁻¹' U
  have hg : IsHarmonicOn g V := isHarmonicOn_comp_holo hh
    (hh.1.preimage (continuous_id.add continuous_const)) (differentiableOn_id.add_const _) (fun _ h => h)
  have hsub : closedBall (0:ℂ) r ⊆ V := by
    intro z hz
    exact hs (show z+x ∈ closedBall x r by simpa [mem_closedBall,dist_eq_norm] using hz)
  have hzs := sphere_subset_closedBall.trans hsub
  have ht : ‖y-x‖ ≤ r/2 := by rwa [← dist_eq_norm_sub]
  have hx := poisson_bounded hr ((isHarmonicOn_continuousOn hg).mono hzs)
    (fun z hz => hp _ (hzs hz)) ht
  rw [← poisson_value hg hr hsub (show y-x ∈ ball (0:ℂ) r by
    rw [mem_ball,dist_zero_right]; linarith),← poisson_value hg hr hsub (mem_ball_self hr)] at hx
  simpa [g] using hx

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! Propagating harmonic bounds through a connected open region. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open LandingHarmonicLaw

def compares (V : Set ℂ) (a b : ℂ) :=
  ∃ M : ℝ, 0 < M ∧ ∀ h : ℂ → ℝ, IsHarmonicOn h V → (∀ z ∈ V, 0 ≤ h z) → h a ≤ M * h b

lemma compares_self (V : Set ℂ) (a : ℂ) : compares V a a :=
  ⟨1,zero_lt_one,fun _ _ _ => by rw [one_mul]⟩

lemma compares.trans {V : Set ℂ} {a b c : ℂ} (h : compares V a b) (h' : compares V b c) :
    compares V a c := by
  obtain ⟨M,hM,h⟩ := h
  obtain ⟨N,hN,h'⟩ := h'
  refine ⟨M*N,mul_pos hM hN,fun f hf hp => ?_⟩
  rw [mul_assoc]
  exact (h f hf hp).trans (mul_le_mul_of_nonneg_left (h' f hf hp) hM.le)

lemma comparison_ball {V : Set ℂ} (ho : IsOpen V) {a : ℂ} (ha : a ∈ V) :
    ∀ᶠ b in 𝓝 a, b ∈ V ∧ ∀ h : ℂ → ℝ, IsHarmonicOn h V → (∀ z ∈ V, 0 ≤ h z) →
      h a ≤ 4*h b ∧ h b ≤ 4*h a := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho a ha
  filter_upwards [ball_mem_nhds a (show 0 < r/4 by positivity)] with b hb'
  have hba := mem_ball.mp hb'
  refine ⟨hb (mem_ball.mpr (by linarith)),fun h hh hp => ⟨?_,?_⟩⟩
  · refine harnack hh hp (half_pos hr) (Subset.trans ?_ hb) (by rw [dist_comm]; linarith)
    exact fun z hz => mem_ball.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z b a])
  exact harnack hh hp (half_pos hr) ((closedBall_subset_ball (by linarith)).trans hb) (by linarith)

lemma comparison_chain {V : Set ℂ} (ho : IsOpen V) (hv : IsPreconnected V)
    {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) : compares V a b := by
  let S := {z ∈ V | compares V a z}
  let T := {z ∈ V | ¬compares V a z}
  have hs : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [comparison_ball ho hx.1] with y hy
    exact ⟨hy.1,hx.2.trans ⟨4,by norm_num,fun f hf hp => (hy.2 f hf hp).1⟩⟩
  have ht : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [comparison_ball ho hx.1] with y hy
    exact ⟨hy.1,fun h => hx.2 (h.trans ⟨4,by norm_num,fun f hf hp => (hy.2 f hf hp).2⟩)⟩
  by_contra h
  have hc : V ⊆ S ∪ T := by intro x hx; exact (em (compares V a x)).imp (And.intro hx) (And.intro hx)
  obtain ⟨x,_,hx,hx'⟩ := hv S T hs ht hc ⟨a,ha,ha,compares_self V a⟩ ⟨b,hb,hb,h⟩
  exact hx'.2 hx.2

lemma comparison_near {V : Set ℂ} (ho : IsOpen V) (hv : IsPreconnected V)
    {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 b, ∀ h : ℂ → ℝ,
      IsHarmonicOn h V → (∀ z ∈ V, 0 ≤ h z) → h a ≤ M*h y := by
  obtain ⟨M,hM,hc⟩ := comparison_chain ho hv ha hb
  refine ⟨M*4,by positivity,?_⟩
  filter_upwards [comparison_ball ho hb] with y hy
  intro h hh hp
  rw [mul_assoc]
  exact (hc _ hh hp).trans (mul_le_mul_of_nonneg_left (hy.2 h hh hp).1 hM.le)

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! An analytic disk fitting inside a prescribed cap and sharing its boundary arc. -/
open Set Filter Metric Complex
open scoped Topology Classical ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open OrderedVisitsKoebe LandingRiemannMap

def lens := disk ∩ ball (1:ℂ) (3/2)

lemma lens_pin : ∃ A : Atlas, A.Pin ∧ A.U = lens := by
  have h0 : (0:ℂ) ∈ lens := ⟨zero_disk,by norm_num [mem_ball]⟩
  have hp : IsPreconnected lens := ((convex_ball (0:ℂ) 1).inter (convex_ball 1 (3/2))).isPreconnected
  have hc : IsPreconnected lensᶜ := by
    rw [lens,compl_inter]
    apply (IsConnected.union _ (isConnected_compl_ball 0 zero_lt_one)
      (isConnected_compl_ball 1 (by norm_num : (0:ℝ) < 3/2))).isPreconnected
    exact ⟨-1,by norm_num [mem_ball],by
      rw [mem_compl_iff,mem_ball,dist_eq_norm_sub,show (-1:ℂ)-1 = -(2:ℂ) by norm_num]
      norm_num⟩
  obtain ⟨A,hA,hc'⟩ := atlas_exists (open_disk.inter isOpen_ball) hp inter_subset_left hc h0
  have ha : A.Centered := hc'
  have hs : A.Site 1 := ⟨one_circ,3/2,by norm_num,by rw [hA,inter_comm]⟩
  have hy := hs.image
  have ht := Atlas.rotateSites one_circ hy one_circ (show A.Site (1*1) by rw [one_mul]; exact hs)
  refine ⟨A.twist one_circ hy,⟨ha.twist one_circ hy,ht.1,?_⟩,?_⟩
  · rw [ht.2.1,one_mul,mul_comm,circle_mul hy]
  ext z
  change 1*z ∈ A.U ↔ _
  rw [one_mul,hA,lens]

lemma lens_near {A : Atlas} (h : A.Pin) :
    A.full 1 = 1 ∧ AnalyticAt ℂ A.full 1 ∧
    ∀ᶠ z in 𝓝 (1:ℂ), z ∈ circ → A.full z ∈ circ := by
  have hc := h.site.clear h.center
  rw [h.tip] at hc
  have hd := hc.hol h.center one_circ
  have he := h.site.full h.center
  rw [h.tip] at he
  refine ⟨he,hd,?_⟩
  filter_upwards [hc,hd.eventually_analyticAt] with z hz hd'
  intro h'
  have := circ_nb h'
  rw [on_circ]
  have ht : Tendsto A.out (𝓝[disk] z) (𝓝 (A.full z)) :=
    (hd'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono self_mem_nhdsWithin (fun _ h => A.full_in h))
  exact tendsto_nhds_unique ht.norm (hz h')

variable {t : ℝ} {z : ℂ}

lemma focus_den (ht : 0 < t) (ht' : t < 1) (hz : dist z 1 < 3/2) :
    1/2 < ‖1+conj (t:ℂ)*z‖ := by
  have hh := norm_sub_norm_le (1+(t:ℂ)) (-(t:ℂ)*(z-1))
  rw [show (1+(t:ℂ))-(-(t:ℂ)*(z-1)) = 1+t*z by ring,
    ← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ) < 1+t),norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht] at hh
  rw [Complex.conj_ofReal]
  rw [dist_eq_norm_sub] at hz
  push_cast at hh
  nlinarith

lemma focus_cap (ht : 0 < t) (ht' : t < 1) (hz : z ∈ lens) :
    dist (diskMobius (t:ℂ) z) 1 < 3*(1-t) := by
  have h := focus_den ht ht' hz.2
  have hn := norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) h)
  rw [dist_eq_norm_sub,diskMobius,div_sub_one hn,
    show z+t-(1+conj (t:ℂ)*z) = (z-1)*((1-t:ℝ):ℂ) by
      rw [conj_ofReal]; push_cast; ring,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr ht'),div_lt_iff₀ (norm_pos_iff.mpr hn)]
  have ha := mem_ball.mp hz.2
  rw [dist_eq_norm_sub] at ha
  nlinarith [mul_lt_mul_of_pos_right ha (sub_pos.mpr ht'),
    mul_lt_mul_of_pos_right h (sub_pos.mpr ht')]

lemma focus_circle (ht : 0 < t) (ht' : t < 1) (hz : z ∈ circ) :
    diskMobius (t:ℂ) z ∈ circ := by
  have hn : 1+conj (t:ℂ)*z ≠ 0 := by
    intro h
    have hv : conj (t:ℂ)*z = -1 := by linear_combination h
    have hw := congrArg norm hv
    rw [norm_mul,norm_conj,on_circ.mp hz,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos ht,
      norm_neg,norm_one] at hw
    exact ht'.ne hw
  rw [on_circ,diskMobius,norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hn)]
  have h : z+t = z * conj (1+conj (t:ℂ)*z) := by
    rw [map_add,map_one,map_mul,starRingEnd_self_apply,mul_add,mul_one,mul_left_comm,
      circle_mul hz,mul_one]
  rw [h,norm_mul,norm_conj,on_circ.mp hz,one_mul]

lemma focus_one (ht : 0 < t) : diskMobius (t:ℂ) 1 = 1 := by
  rw [diskMobius,conj_ofReal,mul_one,div_self]
  exact (show 1+(t:ℂ) = ((1+t:ℝ):ℂ) by push_cast; rfl).trans_ne
    (Complex.ofReal_ne_zero.mpr (by positivity))

lemma focus_analytic (ht : 0 < t) : AnalyticAt ℂ (diskMobius (t:ℂ)) 1 := by
  have he : 1+conj (t:ℂ)*1 ≠ 0 := by
    rw [conj_ofReal,mul_one]
    exact (show 1+(t:ℂ) = ((1+t:ℝ):ℂ) by push_cast; rfl).trans_ne
      (Complex.ofReal_ne_zero.mpr (by positivity))
  unfold diskMobius
  fun_prop (disch := exact he)

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end

section
/-! A uniform lower bound for the continuation through a fixed open corridor. -/
open Set Filter Metric
open scoped Topology Classical
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section
open OrderedVisitsKoebe LandingHarmonicLaw Real

structure Terminal (V : Set ℂ) (d : ℝ) (h : ℂ → ℝ) : Prop where
  harmonic : IsHarmonicOn h V
  bounds : ∀ z ∈ V, 0 ≤ h z ∧ h z ≤ 1
  value : ∀ x ∈ circ, dist x 1 < d → Tendsto h (𝓝[V] x) (𝓝 1)

variable {V : Set ℂ}

lemma cap_disk (hv : Cap V 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ MapsTo g disk V ∧
      g 1 = 1 ∧ AnalyticAt ℂ g 1 ∧ ∀ᶠ z in 𝓝 (1:ℂ), z ∈ circ → g z ∈ circ := by
  obtain ⟨A,hp,hA⟩ := lens_pin
  obtain ⟨h1,hd,hh⟩ := lens_near hp
  obtain ⟨r,hr,h⟩ := hv
  obtain ⟨t,ht,ht'⟩ := exists_between (show max 0 (1-r/3) < 1 from
    max_lt zero_lt_one (by linarith))
  obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
  have ht₀ : ‖(t:ℂ)‖ < 1 := by simpa [abs_of_pos ht₁]
  let g := diskMobius (t:ℂ) ∘ A.full
  have ha : ∀ z ∈ disk, A.full z ∈ lens := fun z hz => by
    rw [A.full_in hz,← hA]
    exact A.outTo hz
  have hb : AnalyticAt ℂ (diskMobius (t:ℂ)) (A.full 1) := h1.symm ▸ focus_analytic ht₁
  refine ⟨g,?_,?_,by rw [show g 1 = diskMobius (t:ℂ) (A.full 1) from rfl,h1,focus_one ht₁],
    hb.comp hd,hh.mono fun _ hz hz' => focus_circle ht₁ ht' (hz hz')⟩
  · intro z hz
    have hd' : DifferentiableAt ℂ A.full z :=
      (A.out_diff hz).congr_of_eventuallyEq ((open_disk.eventually_mem hz).mono
        fun _ h => A.full_in h)
    exact ((diskMobius_hasDerivAt ht₀ (in_disk.mp (ha z hz).1)).differentiableAt.comp z
      hd').differentiableWithinAt
  intro z hz
  exact h ⟨mem_ball.mpr ((focus_cap ht₁ ht' (ha z hz)).trans (by linarith)),
    diskMobius_mem_ball ht₀ (in_disk.mp (ha z hz).1)⟩

lemma cap_lower (hv : Cap V 1) :
    ∃ a ∈ V, ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ h, Terminal V d h → d/π ≤ K*h a := by
  obtain ⟨g,hg,hm,h1,hd,hs⟩ := cap_disk hv
  let K := ‖deriv g 1‖ + 1
  have hk : 0 < K := by unfold K; positivity
  have ha : 0 < 1/K := by positivity
  have ht := (small_multiple ha).eventually (near_cap (hd.eventually_analyticAt.and hs))
  have hl := (small_multiple ha).eventually (cap_lipschitz hd.differentiableAt h1
    (show ‖deriv g 1‖ < K by unfold K; linarith))
  refine ⟨g 0,hm zero_disk,K,hk,?_⟩
  filter_upwards [ht,hl,short_angle ha] with d ht hl hd
  intro h hh
  rw [← div_le_iff₀' hk,show d/π/K = (1/K)*d/π by ring]
  apply mass_inside (isHarmonicOn_comp_holo hh.harmonic open_disk hg (fun _ hz => hm hz))
    (fun _ hz => hh.bounds _ (hm hz)) hd.1 hd.2
  intro θ hθ
  have hle := (ray_chord θ).trans hθ
  obtain ⟨h',h''⟩ := ht _ hle
  have hlt := (hl _ hle).trans_eq (show K*(1/K*d) = d by field_simp)
  exact (hh.value _ (h'' (ray_mem θ)) hlt).comp
    (h'.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm)

lemma terminal_lower (ho : IsOpen V) (hc : IsPreconnected V) (hv : Cap V 1)
    {z : ℂ} (hz : z ∈ V) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ y in 𝓝 z, ∀ d ∈ Ioo (0:ℝ) (1/M),
      ∀ h, Terminal V d h → d/π ≤ M*h y := by
  obtain ⟨a,ha,K,hk,hl⟩ := cap_lower hv
  obtain ⟨N,hn,hc'⟩ := comparison_near ho hc ha hz
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hl)
  obtain ⟨M,hM⟩ := exists_nat_gt (max (1/r) (K*N))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hM
  have hm₀ : (0:ℝ) < M := (by positivity : 0 < 1/r).trans hm
  have hm₁ : 1/(M:ℝ) < r := by
    rw [div_lt_iff₀ hr] at hm
    rw [div_lt_iff₀ hm₀,mul_comm]
    exact hm
  refine ⟨M,by exact_mod_cast hm₀,?_⟩
  filter_upwards [hc',ho.eventually_mem hz] with y hy hy'
  intro d hd h hh
  have he : dist d 0 < r := by rw [Real.dist_eq,sub_zero,abs_of_pos hd.1]; exact hd.2.trans hm₁
  have ht := (hr' he hd.1 h hh).trans
    (mul_le_mul_of_nonneg_left (hy _ hh.harmonic (fun w hw => (hh.bounds w hw).1)) hk.le)
  rw [← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hm'.le (hh.bounds _ hy').1)

end
end Conjectures.BrownianBuriedPoints.ReunionAux
end
