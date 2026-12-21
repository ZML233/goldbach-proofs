import Conjectures.BrownianBuriedPoints.Suslinian.Prob

-- SPDX-License-Identifier: Apache-2.0
-- An endpoint-preserving variant of the community MarkedClosure.Separator
-- argument. The target of an approach can be outside the set being tested.
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.SuslinianAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube
open SupportAux MarkedClosureAux MarkedClosureAux.Panel
open MarkedClosureAux.Branch MarkedClosureAux.Tier
noncomputable section

lemma capture_inside {a b : ℂ} {K O : Set ℂ} {P : Patches} {t : Tier}
    (h : Separates a b K) (hk : IsCompact K) (hs : K ⊆ realm P)
    (ho : IsOpen O) (hko : K ⊆ O) (ha : a ∉ O) (hb : b ∉ O)
    (ht : Before start.step t) (hp : Charts P) (hc : ∀ i, IsClosed (P i))
    (hf : Complete t P) :
    ∃ D, IsCompact D ∧ Low t P D ∧ D ⊆ O ∧ Separates a b D := by
  obtain ⟨M,hm,hM,hsep,hmin⟩ := h.minimal hk
  have hms := hm.trans hs
  obtain ⟨i,j,⟨x,hx,hx'⟩,hij⟩ := Network.interior_cell hms hM hsep.nonempty (network ht hp hc)
  obtain ⟨V,hv,hxv,g,hg⟩ := local_on (show x ≠ a from fun e => ha (e ▸ hko (hm hx)))
    (show x ≠ b from fun e => hb (e ▸ hko (hm hx)))
  obtain ⟨w,hxw,T,hT,hTc,hps,hTs⟩ := (hp i).star (hv.inter ho)
    ⟨hij ⟨hx,hx'⟩,hxv,hko (hm hx)⟩
  let N := M \ (cell j ∩ cell w)
  have hN : IsCompact N := hM.diff ((cell_open j).inter (cell_open w))
  have hNS : M ⊆ N ∪ T := fun z hz => or_iff_not_imp_right.mpr fun hn =>
    ⟨hz,fun e => hn (hps ⟨hij ⟨hz,e.1⟩,e.2⟩)⟩
  have hjoin : b ∈ links Nᶜ a := by
    by_contra hn
    exact (hmin N sdiff_subset hN hn hx).2 ⟨hx',hxw⟩
  obtain ⟨f,U,hu,hU,hf'⟩ := near_of_link hjoin
  have hTl : Low t P T := Low.of_patch ht i (hTs.trans inter_subset_left)
  have htv := hTs.trans (inter_subset_right.trans inter_subset_left)
  have hto := hTs.trans (inter_subset_right.trans inter_subset_right)
  by_contra hex
  have hdiff : ∀ L ⊆ N, IsCompact L → IsConnected L → ∀ p ∈ L ∩ T, ∀ q ∈ L ∩ T,
      f p - g p = f q - g q := by
    intro L hl hlc hconn p hp' q hq'
    obtain ⟨J,hJ,hpJ,hqJ⟩ := hf (hl.trans (sdiff_subset.trans hms)) hlc hconn
      (U ∩ O) (hu.inter ho) (subset_inter (hl.trans hU)
        (hl.trans (sdiff_subset.trans (hm.trans hko)))) _ hp'.1 hq'.1
    have hm' : b ∈ links (J ∪ T)ᶜ a := by
      by_contra hn
      exact hex ⟨J ∪ T,hJ.compact.union hT,hJ.low.union hTl hJ.compact.isClosed hT.isClosed,
        union_subset (hJ.sub.trans inter_subset_right) hto,hn⟩
    obtain ⟨k,hk'⟩ := near_of_link hm'
    have e₁ := compare hf' (hk'.mono subset_union_left) hJ.conn (hJ.sub.trans inter_subset_left) hpJ hqJ
    have e₂ := compare hg (hk'.mono subset_union_right) hTc htv hp'.2 hq'.2
    calc
      _ = (f p - k p) - (g p - k p) := by abel
      _ = _ := by rw [e₁,e₂]; abel
  obtain ⟨k,hk'⟩ := match_fibers hN hT ⟨U,hu,hU,hf'⟩ ⟨V,hv,htv,hg⟩ hdiff
  exact hsep ((hk'.mono hNS).link hM)

def Tracks (Y : Set ℂ) (x p : ℂ) : Prop :=
  ∀ D : Set ℂ, IsCompact D → Disjoint D Y → p ∉ D → x ∉ D →
    x ∈ connectedComponentIn Dᶜ p

lemma Tracks.mono {Y Y' : Set ℂ} {x p : ℂ} (h : Tracks Y x p) (hs : Y ⊆ Y') :
    Tracks Y' x p := fun K hk hd => h K hk (hd.mono_right hs)

def cutOff (a : Tier) (P : Patches) (p : ℂ) (i : Base) (D : Set ℂ) :=
  Low a P D ∧ p ∉ D ∧ Disjoint D (cell i) ∧
    ¬ (connectedComponentIn Dᶜ p ∩ cell i).Nonempty

lemma tracks_iff {a : Tier} {P : Patches} {x p : ℂ}
    (ha : Before start.step a) (hp : Charts P) (hc : ∀ i, IsClosed (P i))
    (hf : Complete a P) :
    Tracks (realm P)ᶜ x p ↔
      ∀ i : Base, x ∈ cell i → ¬ ∃ D, IsCompact D ∧ cutOff a P p i D := by
  constructor
  · rintro h i hi ⟨D,hk,hl,hp',hd,hn⟩
    exact hn ⟨x,h D hk (disjoint_compl_right.mono_left hl.safe) hp'
      (fun e => disjoint_left.mp hd e hi),hi⟩
  · intro h D hk hd hp' hx
    by_contra hn
    have hs : D ⊆ realm P := fun _ hz => not_not.mp (disjoint_left.mp hd hz)
    have hh : Separates p x D := fun e => hn (Links.component e)
    let O := ({p} : Set ℂ)ᶜ ∩ ({x} : Set ℂ)ᶜ
    have ho : IsOpen O := isOpen_compl_singleton.inter isOpen_compl_singleton
    have hdo : D ⊆ O := fun y hy => ⟨fun e => hp' ((mem_singleton_iff.mp e) ▸ hy),
      fun e => hx ((mem_singleton_iff.mp e) ▸ hy)⟩
    obtain ⟨B,hB,hl,hs',he⟩ := capture_inside hh hk hs ho hdo
      (fun h => h.1 (mem_singleton _)) (fun h => h.2 (mem_singleton _)) ha hp hc hf
    have hxo : x ∈ Bᶜ := fun e => (hs' e).2 (mem_singleton _)
    have hpo : p ∉ B := fun e => (hs' e).1 (mem_singleton _)
    obtain ⟨i,hi,hi'⟩ := refine_cell hB.isClosed.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hxo)
    refine h i hi ⟨B,hB,hl,hpo,disjoint_left.mpr (fun _ hz h' =>
      connectedComponentIn_subset _ _ (hi' h') hz),?_⟩
    rintro ⟨z,hz,hz'⟩
    apply he
    apply component_links hB.isClosed.isOpen_compl
    rw [connectedComponentIn_eq hz,← connectedComponentIn_eq (hi' hz')]
    exact mem_connectedComponentIn hxo

variable {Z : Type} [MeasurableSpace Z] {R : Z → Patches} {p : Z → ℂ}

lemma cutOff_test (a : Tier) (h : Family R) (hr : Measurable p) (i : Base) :
    Test (fun z => cutOff a (R z) (p z) i) := by
  intro Y _ g A hg he hk
  refine ((h.pull hg).low_meas a he (fun y => (hk y).isClosed)).inter
    (MeasurableSet.inter (s₁ := {y | p (g y) ∉ A y}) ?_ ((he.misses (cell_open i)).inter
      ((he.open_component hk (hr.comp hg)) _ (cell_open i)).compl))
  exact ((he.graph (fun y => (hk y).isClosed)).preimage
    (measurable_id.prodMk (hr.comp hg))).compl

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
  [StandardBorelSpace Z] [SecondCountableTopology Z]

theorem tracks_version (ν : Measure Z) [IsFiniteMeasure ν] {Y : Z → Set ℂ}
    (hy : Covered (fun z => (Y z)ᶜ)) (hp : Measurable p) :
    ∃ A : Z → Set ℂ, MeasurableSet (Graph A) ∧
      ∀ᵐ z ∂ν, ∀ x, x ∈ A z ↔ Tracks (Y z) x (p z) := by
  obtain ⟨P,hP,hc,he⟩ := hy
  obtain ⟨a,ha,hf⟩ := hP.complete ν
  let E (i : Base) := {z | ∃ D, IsCompact D ∧ cutOff a (P z) (p z) i D}
  have hm (i) : NullMeasurableSet (E i) ν := Panel.Test.project (cutOff_test a hP hp i) ν
  let G (i : Base) := (toMeasurable ν (E i))ᶜ
  have hG : Effros (outside G) :=
    effros_outside fun _ => (measurableSet_toMeasurable _ _).compl
  refine ⟨_,hG.graph (closed_outside G),?_⟩
  filter_upwards [hf,ae_all_iff.mpr fun i => (hm i).toMeasurable_ae_eq] with z hz h' x
  have h := tracks_iff (x := x) (p := p z) ha (hc z) (hP.closed z) (hz (hc z))
  rw [he z,compl_compl] at h
  rw [h]
  exact forall_congr' fun i => imp_congr_right fun _ => not_congr (h' i)

abbrev Tile := {i : Base // IsCompact (closure (cell i))}

def tile (i : Tile) := closure (cell i.val)

lemma tile_compact (i : Tile) : IsCompact (tile i) := i.property

abbrev TestPair := Tile × Tile × ℕ × ℕ × Base

def pairRule (k : TestPair) : Rule := fun d H C =>
  (H ∩ cell k.2.2.2.2).Nonempty ∧
  ∃ x ∈ C ∩ tile k.1, Tracks (C ∩ tile k.1) x (d k.2.2.1) ∧
    Tracks (C ∩ tile k.2.1) x (d k.2.2.2.1)

theorem pair_valid (k : TestPair) : Valid (pairRule k) := by
  refine ⟨?_,?_⟩
  · rintro d C L hs ⟨h,x,hx,hp,hq⟩
    exact ⟨h.mono (inter_subset_inter (closure_mono hs) Subset.rfl),x,⟨hs hx.1,hx.2⟩,
      hp.mono (inter_subset_inter hs Subset.rfl),hq.mono (inter_subset_inter hs Subset.rfl)⟩
  intro ν _ w c hw hc hc1 d hd H hk he
  have : StandardBorelSpace World := world_borel
  let Y := fun z => H z ∩ KSet (view c w z)
  obtain ⟨hv,hk',hp⟩ := view_props hw hc hc1
  have hY : Covered (fun z => (Y z)ᶜ) :=
    Covered.inter (Covered.exterior he hk) (Covered.exposed hv hk' hp)
  have hZ (i : Tile) : Covered (fun z => (Y z ∩ tile i)ᶜ) :=
    Covered.inter hY (Covered.exterior (Effros.const _) (fun _ => tile_compact i))
  obtain ⟨A,hA,ha⟩ := tracks_version ν (Y := fun z => Y z ∩ tile k.1) (hZ k.1) (hd k.2.2.1)
  obtain ⟨B,hB,hb⟩ := tracks_version ν (Y := fun z => Y z ∩ tile k.2.1)
    (hZ k.2.1) (hd k.2.2.2.1)
  have hg : MeasurableSet (Graph Y) := by
    obtain ⟨P,hP,_,he'⟩ := hY
    have hh := (realm_graph hP).compl
    rw [funext he'] at hh
    simpa only [Panel.Graph,mem_compl_iff,compl_ofPred,not_not] using hh
  have hm := null_projection ν ((hg.inter ((tile_compact k.1).isClosed.measurableSet.preimage measurable_snd)).inter (hA.inter hB))
  refine (NullMeasurableSet.inter (he _ (cell_open k.2.2.2.2)).nullMeasurableSet hm).congr ?_
  filter_upwards [ha,hb] with z hz hz'
  change ((H z ∩ cell k.2.2.2.2).Nonempty ∧ ∃ x ∈ Y z ∩ tile k.1, x ∈ A z ∧ x ∈ B z) ↔ _
  simp only [pairRule,hz,hz',Y]

end
end Conjectures.BrownianBuriedPoints.SuslinianAux
