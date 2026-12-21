import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenCircuitStart
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddHelpful

namespace AntimagicResearch.RegularEven.Context

open Finset SimpleGraph AntimagicResearch.Regular AntimagicResearch.RegularEuler
open AntimagicResearch.RegularOdd

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k) (i : ℕ)

noncomputable abbrev HC := D.restGraph i

private noncomputable instance : DecidableRel (D.HC i).Adj := Classical.decRel _
private noncomputable instance (C : (D.HC i).ConnectedComponent) :
    DecidableRel C.toSimpleGraph.Adj := Classical.decRel _

def BadComponent (C : (D.HC i).ConnectedComponent) : Prop :=
  ∃ u : Far G root i, u.val∈C.supp ∧ (D.slices i).links.Bad (D.slices i).sigma k u

def BlockBad (t : Trail (D.HC i)) : Prop :=
  D.BadComponent i ((D.HC i).connectedComponentMk t.first)

def OrdinaryStart (v : V) : Prop :=
  D.restDegree i v < 2*k ∨ ∃ u : Far G root i, u.val=v ∧ ¬(D.slices i).links.Used u

private theorem componentBad_iff_at_far (C : (D.HC i).ConnectedComponent) (u : Far G root i)
    (hu : u.val∈C.supp) :
    D.BadComponent i C ↔ (D.slices i).links.Bad (D.slices i).sigma k u := by
  constructor
  · rintro ⟨v,hv,hbad⟩
    have h := (D.bad_on_restGraph i v).mp hbad
    have e : (D.HC i).Reachable v.val u.val := C.reachable_of_mem_supp hv hu
    exact (D.bad_on_restGraph i u).mpr
      ⟨fun z hz=>h.1 z (e.trans hz),fun z hz=>h.2 z (e.trans hz)⟩
  · intro h
    exact ⟨u,hu,h⟩

theorem blockBad_iff_at_far (t : Trail (D.HC i)) (u : Far G root i) (hu : u.val∈t.p.support) :
    D.BlockBad i t ↔ (D.slices i).links.Bad (D.slices i).sigma k u := by
  apply D.componentBad_iff_at_far i
  exact ConnectedComponent.eq.mpr ((t.p.reachable_of_mem_support hu (by simp)) :
    (D.HC i).Reachable u.val t.first)

private theorem endpoint_unique {W : Type*} {B : Type*} (Q : List B) (ends : B → List W)
    (hn : (Q.flatMap ends).Nodup) {z : W} {a b : B} (ha : a∈Q) (hb : b∈Q)
    (hae : z∈ends a) (hbe : z∈ends b) : a=b := by
  induction Q with
  | nil => simp at ha
  | cons u Q ih =>
    rw [List.flatMap_cons] at hn
    obtain ⟨_,hQ,hD⟩ := List.nodup_append'.mp hn
    rcases List.mem_cons.mp ha with hA|hA
    · rcases List.mem_cons.mp hb with hB|hB
      · exact hA.trans hB.symm
      · exact False.elim (hD (hA ▸ hae) (List.mem_flatMap.mpr ⟨b,hB,hbe⟩))
    · rcases List.mem_cons.mp hb with hB|hB
      · exact False.elim (hD (hB ▸ hbe) (List.mem_flatMap.mpr ⟨a,hA,hae⟩))
      · exact ih hQ hA hB

/-- Native component trail partition. Endpoint uniqueness is on all
trails, including closed ones; closed trails additionally satisfy the
component's exact starting policy. -/
private structure NativePartition (C : (D.HC i).ConnectedComponent) where
  blocks : List (WalkBlock C.toSimpleGraph)
  edges_nodup : (blocks.flatMap (fun t=>t.walk.edges)).Nodup
  edges_cover : ∀ e, e∈blocks.flatMap (fun t=>t.walk.edges) ↔ e∈C.toSimpleGraph.edgeSet
  trails : ∀ t∈blocks, t.walk.IsTrail ∧ ¬t.walk.Nil
  ends_unique : ∀ z, ∀ t∈blocks, ∀ s∈blocks,
    (z=t.u ∨ z=t.v) → (z=s.u ∨ z=s.v) → t=s
  bad_start : ∀ t∈blocks, D.BadComponent i C →
    t.u=t.v ∧ ∃ u : Far G root i, u.val=t.u.val
  good_start : ∀ t∈blocks, t.u=t.v → ¬ D.BadComponent i C → D.OrdinaryStart i t.u.val

private theorem odd_component_not_bad (C : (D.HC i).ConnectedComponent)
    [Fintype C] [DecidableEq C]
    (v : C) (hv : Odd (C.toSimpleGraph.degree v)) : ¬ D.BadComponent i C := by
  classical
  have hc := comp_degree (D.HC i) C v
  have hh : ((D.HC i).neighborSet v.val).ncard = (D.HC i).degree v.val :=
    (D.HC i).ncard_neighborSet v.val
  rw [hc,←hh] at hv
  intro h
  obtain ⟨u,hu,hbad⟩ := h
  have h' := ((D.bad_on_restGraph i u).mp hbad).1 v.val (C.reachable_of_mem_supp hu v.prop)
  change ((D.HC i).neighborSet v.val).ncard=2*k at h'
  rw [h'] at hv
  exact (Nat.not_odd_iff_even.mpr ⟨k,by omega⟩) hv

private theorem exists_native_partition (hG : G.Connected) (hg : G.IsRegularOfDegree (2*k+2))
    (C : (D.HC i).ConnectedComponent) : Nonempty (D.NativePartition i C) := by
  classical
  let _ : Fintype C := Fintype.ofFinite _
  let A := C.toSimpleGraph
  let _ : DecidableRel A.Adj := Classical.decRel _
  by_cases hOdd : ∃ a : C, Odd (A.degree a)
  · obtain ⟨Q,hn,hq,he,hev,ht⟩ := exists_open_trail_partition A C.connected_toSimpleGraph.preconnected hOdd
    obtain ⟨u,hu⟩ := hOdd
    have nBad := D.odd_component_not_bad i C u hu
    refine ⟨⟨Q,hn,hq,?_,?_,?_,?_⟩⟩
    · intro t ht'
      refine ⟨(ht t ht').2,?_⟩
      intro hnil
      exact (ht t ht').1 hnil.eq
    · intro z t ht' s hs' htE hsE
      exact endpoint_unique Q (fun w=>[w.u,w.v]) he ht' hs'
        (by simpa using htE) (by simpa using hsE)
    · intro _ _ hb
      exact (nBad hb).elim
    · intro t ht' hn' _
      exact ((ht t ht').1 hn').elim
  · have hEven (u : C) : Even (C.toSimpleGraph.degree u) :=
      Nat.not_odd_iff_even.mp (fun h=>hOdd ⟨u,h⟩)
    have evRest (u : C) : Even (D.restDegree i u.val) := by
      have hEq := comp_degree (D.HC i) C u
      rw [←(D.HC i).ncard_neighborSet] at hEq
      rw [restDegree,←hEq]
      exact hEven u
    by_cases hEdge : ∃ e, e∈C.toSimpleGraph.edgeSet
    · obtain ⟨e,he⟩ := hEdge
      have hPos : ∃ u : C, 0 < D.restDegree i u.val := by
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨a,?_⟩
          have hD := (show C.toSimpleGraph.Adj a b from he).degree_pos_left
          rw [comp_degree (D.HC i) C a,←(D.HC i).ncard_neighborSet] at hD
          exact hD
      obtain ⟨u,p,hp,hstart⟩ := D.exists_classified_closed_circuit hg hG i C evRest hPos
      let t : WalkBlock C.toSimpleGraph := ⟨u,u,p⟩
      have hnot : ¬p.Nil := by
        intro hn
        have hm := hp.mem_edges_iff.mpr he
        have hp0 := Walk.Nil.eq_nil hn
        rw [hp0] at hm
        simp at hm
      refine ⟨⟨[t],?_,?_,?_,?_,?_,?_⟩⟩
      · simpa [t] using hp.isTrail.edges_nodup
      · intro f
        simpa [t] using (hp.mem_edges_iff (e:=f))
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact ⟨hp.isTrail,hnot⟩
      · intro z a ha b hb _ _
        exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
      · intro a ha hb
        obtain rfl := List.mem_singleton.mp ha
        refine ⟨rfl,?_⟩
        rcases hstart with ⟨v,hv,hb'⟩|⟨hn,_⟩
        · exact ⟨v,hv⟩
        · obtain ⟨v,hvC,hvBad⟩ := hb
          exact (hn v hvC hvBad).elim
      · intro a ha _ hb
        obtain rfl := List.mem_singleton.mp ha
        rcases hstart with ⟨v,hv,hvBad⟩|⟨_,hstart⟩
        · exact (hb ⟨v, hv.symm ▸ u.prop,hvBad⟩).elim
        · exact hstart
    · refine ⟨⟨[],by simp,?_,?_,?_,?_,?_⟩⟩
      · intro e
        have h : e ∉ C.toSimpleGraph.edgeSet := fun he=>hEdge ⟨e,he⟩
        simp [h]
      · simp
      · simp
      · simp
      · simp


private abbrev componentHom (C : (D.HC i).ConnectedComponent) : C.toSimpleGraph →g D.HC i :=
  ⟨Subtype.val,fun h=>h⟩

namespace NativePartition
variable {D i} {C : (D.HC i).ConnectedComponent}
    (P : D.NativePartition i C)

private noncomputable def lift (t : {t // t∈P.blocks}) : Trail (D.HC i) where
  first := t.val.u.val
  last := t.val.v.val
  p := t.val.walk.map (D.componentHom i C)
  isTrail := by
    rw [Walk.isTrail_def,Walk.edges_map]
    exact (P.trails t.val t.prop).1.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
  notNil := by
    rw [Walk.not_nil_iff_lt_length,Walk.length_map]
    exact Walk.not_nil_iff_lt_length.mp (P.trails t.val t.prop).2

private noncomputable def lifted : List (Trail (D.HC i)) :=
  P.blocks.attach.map P.lift

private theorem lift_ends (t : {t // t∈P.blocks}) {z : V} (hz : (P.lift t).End _ z) :
    ∃ w : C, w.val=z ∧ (w=t.val.u ∨ w=t.val.v) := by
  rcases hz with hz|hz
  · exact ⟨t.val.u,hz.symm,Or.inl rfl⟩
  · exact ⟨t.val.v,hz.symm,Or.inr rfl⟩

private theorem ends_component (t : Trail (D.HC i)) (ht : t∈P.lifted) {z : V}
    (h : t.End _ z) : z∈C.supp := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨w,rfl,_⟩ := P.lift_ends a h
  exact w.prop

private theorem ends_unique_lift (t : Trail (D.HC i)) (ht : t∈P.lifted) (t' : Trail (D.HC i))
    (ht' : t'∈P.lifted) {z : V} (h : t.End _ z) (h' : t'.End _ z) : t=t' := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht'
  obtain ⟨v,hv,va⟩ := P.lift_ends a h
  obtain ⟨w,hw,wb⟩ := P.lift_ends b h'
  have he : v=w := Subtype.ext (hv.trans hw.symm)
  have hab := P.ends_unique v a.val a.prop b.val b.prop va (he.symm ▸ wb)
  exact congrArg P.lift (Subtype.ext hab)

private theorem bad_start_lift (t : Trail (D.HC i)) (ht : t∈P.lifted)
    (hb : D.BlockBad i t) : t.first=t.last ∧ t.first∈layer G root (i+1) := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  have badC : D.BadComponent i C := by
    have eq : (D.HC i).connectedComponentMk (P.lift a).first = C := a.val.u.prop
    rwa [BlockBad,eq] at hb
  obtain ⟨ha,u,hu⟩ := P.bad_start a.val a.prop badC
  refine ⟨congrArg Subtype.val ha,?_⟩
  change a.val.u.val∈layer G root (i+1)
  exact hu ▸ u.prop

private theorem good_start_lift (t : Trail (D.HC i)) (ht : t∈P.lifted)
    (hc : t.first=t.last) (hb : ¬D.BlockBad i t) : D.OrdinaryStart i t.first := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  have hC : ¬ D.BadComponent i C := by
    have eq : (D.HC i).connectedComponentMk (P.lift a).first = C := a.val.u.prop
    rwa [BlockBad,eq] at hb
  exact P.good_start a.val a.prop (Subtype.ext hc) hC

private theorem lift_bag :
    bag (D.HC i) P.lifted =
      (P.blocks.flatMap (fun t=>t.walk.edges)).map (Sym2.map (fun u : C=>u.val)) := by
  simp only [bag,lifted,List.flatMap_map,Trail.edges,lift,Walk.edges_map,
    componentHom, List.map_flatMap]
  simp only [List.flatMap]
  congr 1
  exact List.attach_map_val (l:=P.blocks) (f:=fun t=>t.walk.edges.map (Sym2.map (fun u:C=>u.val)))

private theorem lift_nodup : (bag (D.HC i) P.lifted).Nodup := by
  rw [P.lift_bag]
  exact P.edges_nodup.map (Sym2.map.injective Subtype.val_injective)

private theorem lift_edge_iff (e : Sym2 V) :
    e∈bag (D.HC i) P.lifted ↔ ∃ f : C.toSimpleGraph.edgeSet,
      Sym2.map (fun u : C=>u.val) f.val=e := by
  rw [P.lift_bag,List.mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,(P.edges_cover f).mp hf⟩,rfl⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.val,(P.edges_cover f.val).mpr f.prop,rfl⟩

private theorem disjoint_component_bags {C' : (D.HC i).ConnectedComponent}
    (P' : D.NativePartition i C') (hn : C≠C') :
    (bag (D.HC i) P.lifted).Disjoint (bag (D.HC i) P'.lifted) := by
  intro e he he'
  obtain ⟨a,ha⟩ := (P.lift_edge_iff e).mp he
  obtain ⟨b,hb⟩ := (P'.lift_edge_iff e).mp he'
  let EA := (D.HC i).edgeSetEquivSigmaConnectedComponent.symm ⟨C,a⟩
  let EB := (D.HC i).edgeSetEquivSigmaConnectedComponent.symm ⟨C',b⟩
  have eq : EA=EB := Subtype.ext (ha.trans hb.symm)
  have H := congrArg (fun g : (D.HC i).edgeSet=>((D.HC i).edgeSetEquivSigmaConnectedComponent g).1) eq
  apply hn
  simpa only [EA,EB,Equiv.apply_symm_apply] using H

end NativePartition

/-- The complete actual residual graph partition, including chosen
starts and the common badness classification on every far support point. -/
theorem exists_classified_partition (hG : G.Connected) (hg : G.IsRegularOfDegree (2*k+2)) :
    ∃ Q : List (Trail (D.restGraph i)), ∃ Bad : Trail (D.restGraph i) → Prop,
      (bag (D.restGraph i) Q).Nodup ∧
      (∀ e, e∈bag (D.restGraph i) Q ↔ e∈(D.restGraph i).edgeSet) ∧
      (∀ z, ∀ t∈Q, ∀ t'∈Q, t.End _ z → t'.End _ z → t=t') ∧
      (∀ t∈Q, Bad t → t.first=t.last ∧ t.first∈layer G root (i+1)) ∧
      (∀ u : Far G root i, ∀t∈Q,u.val∈t.p.support →
        (Bad t ↔ (D.slices i).links.Bad (D.slices i).sigma k u)) ∧
      (∀t∈Q,t.first=t.last → ¬Bad t →
        D.restDegree i t.first < 2*k ∨ ∃ u : Far G root i,
          u.val=t.first ∧ ¬(D.slices i).links.Used u) := by
  classical
  let H := D.HC i
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let comps := (univ : Finset H.ConnectedComponent).toList
  let P (C : H.ConnectedComponent) : D.NativePartition i C :=
    Classical.choice (D.exists_native_partition i hG hg C)
  let Q := comps.flatMap (fun C=>(P C).lifted)
  have eqBag : bag H Q = comps.flatMap (fun C=>bag H (P C).lifted) := by
    simp only [Q,bag,List.flatMap_assoc]
  refine ⟨Q,D.BlockBad i,?_,?_,?_,?_,?_,?_⟩
  · rw [eqBag]
    apply List.nodup_flatMap.mpr
    refine ⟨fun C _=>(P C).lift_nodup,?_⟩
    have hn : comps.Nodup := nodup_toList _
    exact hn.imp (fun H => (P _).disjoint_component_bags (P _) H)
  · intro e
    rw [eqBag,List.mem_flatMap]
    constructor
    · rintro ⟨C,_,h⟩
      obtain ⟨a,ha⟩ := ((P C).lift_edge_iff e).mp h
      let ea := H.edgeSetEquivSigmaConnectedComponent.symm ⟨C,a⟩
      have hh : ea.val=e := ha
      exact hh ▸ ea.prop
    · intro h
      let ea : H.edgeSet := ⟨e,h⟩
      let f := H.edgeSetEquivSigmaConnectedComponent ea
      refine ⟨f.1,mem_toList.mpr (mem_univ _),((P f.1).lift_edge_iff e).mpr ⟨f.2,?_⟩⟩
      exact congrArg Subtype.val (H.edgeSetEquivSigmaConnectedComponent.symm_apply_apply ea)
  · intro z t ht u hu e₁ e₂
    obtain ⟨C,_,ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨E,_,hu'⟩ := List.mem_flatMap.mp hu
    have hC : H.connectedComponentMk z=C := (P C).ends_component t ht' e₁
    have hE : H.connectedComponentMk z=E := (P E).ends_component u hu' e₂
    have he : E=C := hE.symm.trans hC
    rw [he] at hu'
    exact (P C).ends_unique_lift t ht' u hu' e₁ e₂
  · intro t ht hB
    obtain ⟨C,_,ht'⟩ := List.mem_flatMap.mp ht
    exact (P C).bad_start_lift t ht' hB
  · intro u t _ hu
    exact D.blockBad_iff_at_far i t u hu
  · intro t ht hc hb
    obtain ⟨C,_,ht'⟩ := List.mem_flatMap.mp ht
    exact (P C).good_start_lift t ht' hc hb


end AntimagicResearch.RegularEven.Context
