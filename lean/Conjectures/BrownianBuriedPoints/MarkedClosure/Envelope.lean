import Conjectures.BrownianBuriedPoints.MarkedClosure.Separator

-- SPDX-License-Identifier: Apache-2.0

/-! # A measurable version of the ordinary component closure

The measurable envelope of a component is minimal for tests by open
sets. If its part in the original space were disconnected, the uniform
rank would furnish a measurable test contradicting this minimality.
Uses the Apache-2.0 envelope construction from the MarkedClosure desk.
-/

open Set Filter Topology TopologicalSpace MeasureTheory
open Metric hiding mem_closure_iff
noncomputable section
namespace Conjectures.BrownianBuriedPoints.MarkedClosureAux
open Branch Tier

namespace Panel

lemma exists_separated {S : Set ℂ} (hn : ¬ IsPreconnected S) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ S ⊆ U ∪ V ∧
      (S ∩ U).Nonempty ∧ (S ∩ V).Nonempty := by
  unfold IsPreconnected at hn
  push Not at hn
  obtain ⟨u,v,hu,hv,hcov,hm,hv',hd⟩ := hn
  have hs : SeparatedNhds (S ∩ u) (S ∩ v) := by
    apply separatedNhds_iff_disjoint.mpr
    apply completely_normal
    · refine disjoint_left.mpr fun x hx h => ?_
      obtain ⟨y,hy,hy',huy⟩ := mem_closure_iff.mp hx v hv h.2
      exact not_nonempty_iff_eq_empty.mpr hd ⟨y,hy',huy,hy⟩
    · refine disjoint_left.mpr fun x h hx => ?_
      obtain ⟨y,hy,hy',hvy⟩ := mem_closure_iff.mp hx u hu h.2
      exact not_nonempty_iff_eq_empty.mpr hd ⟨y,hy',hy,hvy⟩
  obtain ⟨U,V,hU,hV,h₁,h₂,hdis⟩ := hs
  obtain ⟨a,ha,ha'⟩ := hm
  obtain ⟨b,hb,hb'⟩ := hv'
  refine ⟨U,V,hU,hV,hdis,?_,⟨a,ha,h₁ ⟨ha,ha'⟩⟩,b,hb,h₂ ⟨hb,hb'⟩⟩
  intro x hx
  exact (hcov hx).imp (fun h => h₁ ⟨hx,h⟩) (fun h => h₂ ⟨hx,h⟩)

lemma barrier {X : Set ℂ} {a : ℂ} (ha : a ∈ X) (hb : Bornology.IsBounded X)
    (hn : ¬ IsPreconnected X) :
    ∃ b ∈ X, ∃ K, IsCompact K ∧ K ⊆ Xᶜ ∧ Separates a b K := by
  obtain ⟨U,V,hU,hV,hD,hcov,h1,h2⟩ := exists_separated hn
  have he : ∃ A B : Set ℂ, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ X ⊆ A ∪ B ∧ a ∈ A ∧
      (X ∩ B).Nonempty := by
    rcases hcov ha with h|h
    · exact ⟨U,V,hU,hV,hD,hcov,h,h2⟩
    exact ⟨V,U,hV,hU,hD.symm,hcov.trans (union_comm _ _).le,h,h1⟩
  obtain ⟨A,B,hA,hB,hd,hs,ha',b,hb',hbB⟩ := he
  obtain ⟨r,hr⟩ := hb.subset_ball a
  let O := A ∩ ball a r
  let W := B ∪ (closedBall a r)ᶜ
  have ho : IsOpen O := hA.inter isOpen_ball
  have hw : IsOpen W := hB.union isClosed_closedBall.isOpen_compl
  have hd' : Disjoint O W := disjoint_left.mpr fun _ h e =>
    e.elim (disjoint_left.mp hd h.1) (fun j => j (ball_subset_closedBall h.2))
  let K := closedBall a r \ (O ∪ W)
  refine ⟨b,hb',K,(isCompact_closedBall _ _).diff (ho.union hw),?_,?_⟩
  · exact fun _ h h' => h.2 ((hs h').imp (fun e => ⟨e,hr h'⟩) Or.inl)
  have hk : Kᶜ ⊆ O ∪ W := by
    intro z hz
    by_contra h
    exact hz ⟨Classical.byContradiction fun e => h (Or.inr (Or.inr e)),h⟩
  rintro ⟨L,_,hc,hla,hl,hlb⟩
  have hout := IsPreconnected.subset_left_of_subset_union ho hw hd' (hl.trans hk)
    ⟨a,hla,ha',hr ha⟩ hc
  exact disjoint_left.mp hd' (hout hlb) (Or.inl hbB)

lemma component_links {S : Set ℂ} (ho : IsOpen S) (a : ℂ) :
    connectedComponentIn S a ⊆ links S a := by
  intro b hb
  have ha : a ∈ S := connectedComponentIn_nonempty_iff.mp ⟨b,hb⟩
  have hpc := ho.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨γ,hγ⟩ := hpc.joinedIn a (mem_connectedComponentIn ha) b hb
  refine ⟨range γ,isCompact_range γ.continuous,isPreconnected_range γ.continuous,
    ⟨0,γ.source⟩,?_,⟨1,γ.target⟩⟩
  rintro _ ⟨t,rfl⟩
  exact connectedComponentIn_subset _ _ (hγ t)

lemma miss_cell {a b : ℂ} {K : Set ℂ} (hk : IsCompact K) (hb : b ∉ K)
    (hs : Separates a b K) :
    ∃ i : Base, b ∈ cell i ∧ ¬ (connectedComponentIn Kᶜ a ∩ cell i).Nonempty := by
  have ho := hk.isClosed.isOpen_compl
  obtain ⟨i,hb',hi⟩ := refine_cell ho.connectedComponentIn
    (mem_connectedComponentIn (show b ∈ Kᶜ from hb))
  refine ⟨i,hb',?_⟩
  rintro ⟨x,hx,hx'⟩
  apply hs
  apply component_links ho a
  rw [connectedComponentIn_eq hx,← connectedComponentIn_eq (hi hx')]
  exact mem_connectedComponentIn hb

variable {Z : Type} [MeasurableSpace Z] {r : Z → ℂ} {A : Z → Set ℂ}

lemma Effros.open_component (ha : Effros A) (hc : ∀ z, IsCompact (A z))
    (hr : Measurable r) : Effros (fun z => connectedComponentIn (A z)ᶜ (r z)) := by
  intro U _
  let W (s : Finset Base) := {x | (connectedComponentIn (region s) x ∩ U).Nonempty}
  have hw (s) : IsOpen (W s) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨b,hb,hb'⟩
    have hx : x ∈ region s := connectedComponentIn_nonempty_iff.mp ⟨b,hb⟩
    filter_upwards [(region_open s).connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hx)] with y hy
    exact ⟨b,connectedComponentIn_eq hy ▸ hb,hb'⟩
  have he : Hit (fun z => connectedComponentIn (A z)ᶜ (r z)) U =
      ⋃ s, r ⁻¹' W s ∩ {z | Disjoint (A z) (region s)} := by
    ext z
    constructor
    · rintro ⟨x,hx,hxu⟩
      have ho := (hc z).isClosed.isOpen_compl
      obtain ⟨D,hD,hcD,hd,hs,hx'⟩ := component_links ho _ hx
      obtain ⟨s,h₁,h₂⟩ := refine_region hD ho hs
      exact mem_iUnion.mpr ⟨s,⟨x,hcD.subset_connectedComponentIn hd h₁ hx',hxu⟩,
        disjoint_left.mpr fun _ h h' => h₂ h' h⟩
    · intro hz
      obtain ⟨s,⟨x,hx,hxu⟩,hs⟩ := mem_iUnion.mp hz
      have hsub : region s ⊆ (A z)ᶜ := fun _ h h' => disjoint_left.mp hs h' h
      exact ⟨x,connectedComponentIn_mono (r z) hsub hx,hxu⟩
  rw [he]
  exact MeasurableSet.iUnion fun s =>
    ((hw s).measurableSet.preimage hr).inter (ha.misses (region_open s))

section
variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
variable (D T : Z → Set ℂ)

noncomputable def flags (i : Base) : Set Z :=
  toMeasurable μ (Hit D (cell i)) ∩ Hit T (cell i)

noncomputable def envelope : Z → Set ℂ := outside (flags μ D T)

omit [IsFiniteMeasure μ] in
lemma envelope_effros (ht : Effros T) : Effros (envelope μ D T) :=
  effros_outside fun i => (measurableSet_toMeasurable _ _).inter (ht _ (cell_open i))

omit [IsFiniteMeasure μ] in
lemma envelope_sub (ht : ∀ z, IsCompact (T z)) (z : Z) : envelope μ D T z ⊆ T z := by
  intro x hx
  by_contra hn
  obtain ⟨i, hi, hs⟩ := refine_cell (ht z).isClosed.isOpen_compl hn
  obtain ⟨y, hy, hi'⟩ := (hx i hi).2
  exact hs hi' hy

omit [IsFiniteMeasure μ] in
lemma envelope_compact (ht : ∀ z, IsCompact (T z)) (z : Z) :
    IsCompact (envelope μ D T z) :=
  (ht z).of_isClosed_subset (closed_outside _ _) (envelope_sub μ D T ht z)

omit [IsFiniteMeasure μ] in
lemma sub_envelope (h : ∀ z, D z ⊆ T z) (z : Z) : D z ⊆ envelope μ D T z := by
  intro x hx i hi
  exact ⟨subset_toMeasurable _ (Hit D (cell i)) ⟨x,hx,hi⟩,x,h z hx,hi⟩

end
variable {P : Z → Patches} {D T X : Z → Set ℂ}

lemma realm_graph (h : Family P) : MeasurableSet (Graph (fun z => realm (P z))) := by
  have he : Graph (fun z => realm (P z)) = ⋃ i, Graph (fun z => P z i) := by
    ext z
    simp [Graph,realm]
  rw [he]
  exact MeasurableSet.iUnion fun i => (h.meas i).graph (fun z => h.closed z i)

def cut (a : Tier) (P : Patches) (x : ℂ) (i : Base) (K : Set ℂ) :=
  Low a P K ∧ ¬ (connectedComponentIn Kᶜ x ∩ cell i).Nonempty

lemma test_cut (a : Tier) (h : Family P) (hr : Measurable r) (i : Base) :
    Test (fun z => cut a (P z) (r z) i) := by
  intro Y _ g A hg ha hc
  exact ((h.pull hg).low_meas a ha (fun y => (hc y).isClosed)).inter
    ((ha.open_component hc (hr.comp hg)) _ (cell_open i)).compl

variable (μ : Measure Z) [IsFiniteMeasure μ]

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z]

lemma inside_hit (h : Family P) (hr : Measurable r) (i : Base) :
    NullMeasurableSet {z | r z ∈ (realm (P z))ᶜ ∧ ((realm (P z))ᶜ ∩ cell i).Nonempty} μ := by
  have h₁ : MeasurableSet {z | r z ∈ (realm (P z))ᶜ} :=
    (realm_graph h).compl.preimage (measurable_id.prodMk hr)
  have h₂ : MeasurableSet {p : Z × ℂ | p.2 ∈ (realm (P p.1))ᶜ ∩ cell i} :=
    (realm_graph h).compl.inter ((cell_open i).measurableSet.preimage measurable_snd)
  exact h₁.nullMeasurableSet.inter (null_projection μ h₂)

omit [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z] in
lemma envelope_hits (T : Z → Set ℂ) (i : Base) {s : Set Z} (hs : NullMeasurableSet s μ)
    (he : Hit D (cell i) ⊆ s) : Hit (envelope μ D T) (cell i) ≤ᵐ[μ] s := by
  have h : Hit D (cell i) ≤ᵐ[μ] s := Eventually.of_forall fun _ hz => he hz
  filter_upwards [cover_le_null hs h] with z hz
  rintro ⟨x,hx,hi⟩
  exact hz (hx i hi).1

/-- The same envelope works for every mark, including when the mark
lies outside the set and the component is empty. -/
theorem envelope_component (hc : ∀ z, IsCompact (T z)) (hr : Measurable r)
    (hs : ∀ z, X z ⊆ T z) (hd : ∀ z, D z = connectedComponentIn (X z) (r z))
    (h : Family P) (hp : ∀ z, Charts (P z))
    (he : ∀ z, (realm (P z))ᶜ = envelope μ D T z ∩ X z) :
    ∀ᵐ z ∂μ, envelope μ D T z = closure (D z) := by
  let H := envelope μ D T
  let Y := fun z => (realm (P z))ᶜ
  have hD (z) : D z ⊆ X z := (hd z).le.trans (connectedComponentIn_subset _ _)
  have hH (z) : D z ⊆ H z := sub_envelope μ D T (fun w => (hD w).trans (hs w)) z
  have hY (z) : D z ⊆ Y z := (subset_inter (hH z) (hD z)).trans (he z).ge
  have h₁ : ∀ᵐ z ∂μ, ∀ i : Base, (H z ∩ cell i).Nonempty →
      r z ∈ Y z ∧ (Y z ∩ cell i).Nonempty := by
    refine ae_all_iff.mpr fun i => envelope_hits μ T i (inside_hit μ h hr i) ?_
    rintro z ⟨x,hx,hi⟩
    have hr' := connectedComponentIn_nonempty_iff.mp ⟨x,(hd z).le hx⟩
    exact ⟨hY z ((hd z).ge (mem_connectedComponentIn hr')),x,hY z hx,hi⟩
  obtain ⟨a,ha,ha'⟩ := h.complete μ
  have h₂ : ∀ᵐ z ∂μ, ∀ i : Base, (H z ∩ cell i).Nonempty →
      ¬ ∃ K, IsCompact K ∧ cut a (P z) (r z) i K := by
    refine ae_all_iff.mpr fun i =>
      envelope_hits μ T i (Test.project (test_cut a h hr i) μ).compl ?_
    rintro z ⟨x,hx,hi⟩ ⟨K,_,hl,hn⟩
    have hm : D z ⊆ Kᶜ := fun _ e he' => hY z e (hl.safe he')
    have hr' := connectedComponentIn_nonempty_iff.mp ⟨x,(hd z).le hx⟩
    have hd' : IsPreconnected (D z) := by rw [hd]; exact isPreconnected_connectedComponentIn
    exact hn ⟨x,hd'.subset_connectedComponentIn ((hd z).ge (mem_connectedComponentIn hr')) hm hx,hi⟩
  filter_upwards [h₁,h₂,ha'] with z hi hn hf
  refine Subset.antisymm ?_ (closure_minimal (hH z) (envelope_compact μ D T hc z).isClosed)
  intro x hx
  apply mem_closure_iff.mpr
  intro U hu hxu
  obtain ⟨i,hxi,his⟩ := refine_cell hu hxu
  obtain ⟨hr',y,hy,hyi⟩ := hi i ⟨x,hx,hxi⟩
  have hyh : Y z ⊆ H z := (he z).le.trans inter_subset_left
  have hyx : Y z ⊆ X z := (he z).le.trans inter_subset_right
  have hconn : IsPreconnected (Y z) := by
    by_contra hno
    obtain ⟨b,hb,K,hk,hks,hsep⟩ := barrier hr' ((hc z).isBounded.subset (hyx.trans (hs z))) hno
    have hkr : K ⊆ realm (P z) := hks.trans (compl_compl _).le
    obtain ⟨J,hJ,hJl,hJs⟩ := hsep.capture hk hkr hr' hb ha (hp z) (h.closed z) (hf (hp z))
    obtain ⟨j,hbj,hjn⟩ := miss_cell hJ (fun e => hb (hJl.safe e)) hJs
    exact hn j ⟨b,hyh hb,hbj⟩ ⟨J,hJ,hJl,hjn⟩
  exact ⟨y,his hyi,(hd z).ge (hconn.subset_connectedComponentIn hr' hyx hy)⟩

end Panel
open Panel Transverse Signs FrozenTargets
open LocalAccessMain (PropertyS)
variable {Z : Type} [MeasurableSpace Z] {A B : Z → Set ℂ}

/-- A measurable countable cover by closed sets with fine local connections. -/
def Covered (A : Z → Set ℂ) :=
  ∃ P, Family P ∧ (∀ z, Charts (P z)) ∧ ∀ z, realm (P z) = A z

namespace Covered

lemma index {I : Type} [Nonempty I] [Countable I] (P : Z → I → Set ℂ)
    (hm : ∀ i, Effros (fun z => P z i)) (hc : ∀ z i, IsClosed (P z i))
    (hp : ∀ z i, Fine (P z i)) (he : ∀ z, (⋃ i, P z i) = A z) :
    Covered A := by
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  refine ⟨fun z n => P z (f n),⟨fun n => hm _,fun z n => hc _ _⟩,fun z n => hp _ _,?_⟩
  intro z
  rw [← he z]
  refine Subset.antisymm (iUnion_subset fun n => subset_iUnion _ (f n)) ?_
  apply iUnion_subset
  intro i
  obtain ⟨n,rfl⟩ := hf i
  exact subset_iUnion (fun n => P z (f n)) n

lemma union (ha : Covered A) (hb : Covered B) : Covered (fun z => A z ∪ B z) := by
  obtain ⟨P,hp,hf,he⟩ := ha
  obtain ⟨Q,hq,hg,he'⟩ := hb
  apply index (fun z => Sum.elim (P z) (Q z))
  · rintro (i|i)
    · exact hp.meas i
    · exact hq.meas i
  · rintro z (i|i)
    · exact hp.closed z i
    · exact hq.closed z i
  · rintro z (i|i)
    · exact hf z i
    · exact hg z i
  · intro z
    rw [← he z,← he' z]
    ext x
    simp [realm,Sum.exists]

lemma exterior (ha : Effros A) (hc : ∀ z, IsCompact (A z)) :
    Covered (fun z => (A z)ᶜ) := by
  classical
  let P := fun z d => if Disjoint (shell d) (A z) then shell d else ∅
  apply index P
  · intro d U _
    have he : Hit (fun z => P z d) U = {z | Disjoint (shell d) (A z)} ∩
        {z : Z | (shell d ∩ U).Nonempty} := by
      ext z
      by_cases h : Disjoint (shell d) (A z) <;> simp [P,Hit,h]
    rw [he]
    exact ((Effros.const (shell d)).disjoint_closed ha (fun _ => isClosed_closedBall)
      (fun z => (hc z).isClosed)).inter (MeasurableSet.const _)
  · intro z d
    unfold P
    split
    · exact isClosed_closedBall
    · exact isClosed_empty
  · intro z d
    unfold P
    split
    · exact Fine.convex isClosed_closedBall (convex_closedBall _ _)
    · exact Fine.convex isClosed_empty convex_empty
  · intro z
    refine Subset.antisymm (iUnion_subset fun d => ?_) ?_
    · unfold P
      split
      · next h => exact fun _ hz => disjoint_left.mp h hz
      · exact empty_subset _
    intro x hx
    obtain ⟨d,hd,hd'⟩ := disk (hc z).isClosed.isOpen_compl hx
    have h : Disjoint (shell d) (A z) := disjoint_left.mpr fun _ hz => hd' hz
    exact mem_iUnion.mpr ⟨d,by rw [show P z d = shell d from ite_eq_left h]; exact ball_subset_closedBall hd⟩

lemma exposed (ha : Effros A) (hc : ∀ z, IsCompact (A z)) (hp : ∀ z, PropertyS (A z)) :
    Covered (fun z => (KSet (A z))ᶜ) := by
  let W (z : Z) (n : ℕ) := closure (connectedComponentIn (A z)ᶜ (denseSeq ℂ n))
  have hW : Covered (fun z => realm (W z)) :=
    ⟨W,⟨fun n => (ha.domain_hit hc (denseSeq ℂ n)).closed,fun _ _ => isClosed_closure⟩,
      fun z _ => Fine.domain (hc z).isClosed (hp z) _,fun _ => rfl⟩
  have he : (fun z => (KSet (A z))ᶜ) = fun z => (A z)ᶜ ∪ realm (W z) := by
    funext z
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ A z
      · right
        have h' : ∃ y : ℂ, y ∉ A z ∧ x ∈ frontier (connectedComponentIn (A z)ᶜ y) :=
          Classical.byContradiction fun hn => hx ⟨h,hn⟩
        obtain ⟨y,hy,hf⟩ := h'
        obtain ⟨n,hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open
          ((hc z).isClosed.isOpen_compl.connectedComponentIn (x := y))
          ⟨y,mem_connectedComponentIn hy⟩
        refine mem_iUnion.mpr ⟨n,?_⟩
        unfold W
        rw [← connectedComponentIn_eq hn]
        exact hf.1
      exact Or.inl h
    rintro (hx|hx) hk
    · exact hx hk.1
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    refine hk.2 ⟨denseSeq ℂ n,?_,hn,fun h => connectedComponentIn_subset _ _
      (interior_subset h) hk.1⟩
    intro h
    unfold W at hn
    rw [connectedComponentIn_eq_empty (not_not.mpr h),closure_empty] at hn
    exact hn
  rw [he]
  exact (exterior ha hc).union hW

end Covered

lemma Covered.inter {X Y : Z → Set ℂ} (hx : Covered (fun z => (X z)ᶜ))
    (hy : Covered (fun z => (Y z)ᶜ)) : Covered (fun z => (X z ∩ Y z)ᶜ) := by
  simp only [compl_inter]
  exact hx.union hy

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z]
  {r : Z → ℂ} (μ : Measure Z) [IsFiniteMeasure μ]

theorem version {X : Z → Set ℂ} (ha : Effros A) (hc : ∀ z, IsCompact (A z))
    (hs : ∀ z, X z ⊆ A z) (hx : Covered (fun z => (X z)ᶜ)) (hr : Measurable r) :
    ∃ H, (∀ z, IsCompact (H z)) ∧ Effros H ∧
      ∀ᵐ z ∂μ, H z = closure (connectedComponentIn (X z) (r z)) := by
  let D (z) := connectedComponentIn (X z) (r z)
  have hm := envelope_effros μ D A ha
  have hk := envelope_compact μ D A hc
  refine ⟨envelope μ D A,hk,hm,?_⟩
  obtain ⟨P,hp,hf,he⟩ := Covered.inter (Covered.exterior hm hk) hx
  apply envelope_component μ hc hr hs (fun _ => rfl) hp hf
  intro z
  rw [he z,compl_compl]

theorem restricted_version (ha : Effros A) (hb : Effros B)
    (hc : ∀ z, IsCompact (A z)) (hd : ∀ z, IsCompact (B z))
    (hp : ∀ z, PropertyS (B z)) (hr : Measurable r) :
    ∃ H, (∀ z, IsCompact (H z)) ∧ Effros H ∧
      ∀ᵐ z ∂μ, H z = closure (connectedComponentIn (KSet (B z) ∩ A z) (r z)) :=
  version μ ha hc (fun _ => inter_subset_right)
    (Covered.inter (Covered.exposed hb hd hp) (Covered.exterior ha hc)) hr

open ExcursionsBrownianBase in
theorem marked_version (ν : Measure (Ω × ℂ)) [IsFiniteMeasure ν] :
    ∃ H, (∀ z, IsCompact (H z)) ∧ Effros H ∧
      ∀ᵐ z ∂ν, H z = closure (DComp z.1 1 z.2) := by
  let A (z : Ω × ℂ) := T z.1 1
  have ha : Effros A :=
    effros_trace 0 1 (g := fun z : Ω × ℂ => X z.1) fun _ => by unfold X; fun_prop
  have hc (z) : IsCompact (A z) := isCompact_Icc.image (continuous_X z.1)
  have hp (z) : PropertyS (A z) := by
    have h := LocalAccessMain.propertyS_of_two_intervals (continuous_X z.1)
      zero_le_one zero_le_one
    rwa [union_self] at h
  exact version ν ha hc (X := fun z => KSet (A z)) (fun _ _ h => h.1)
    (Covered.exposed ha hc hp) measurable_snd

end Conjectures.BrownianBuriedPoints.MarkedClosureAux
