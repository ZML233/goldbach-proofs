import Conjectures.AntimagicGraphs.RegularGraphsComplete.Euler

namespace AntimagicResearch.RegularEuler

open SimpleGraph Finset SimpleGraph.Walk

variable {V : Type*} (G : SimpleGraph V)

/-- Add a dummy vertex, adjacent exactly to the vertices satisfying A. -/
def dummy (A : V → Prop) : SimpleGraph (Option V) where
  Adj a b := match a,b with
    | none, none => False
    | none, some b => A b
    | some a, none => A a
    | some a, some b => G.Adj a b
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> first | exact h | exact (show G.Adj _ _ from h).symm⟩
  loopless := ⟨by
    intro a
    cases a with
    | none => exact id
    | some a => exact G.irrefl⟩

variable {G}

private def dummyEmbedding (A : V → Prop) : G →g dummy G A :=
  ⟨Option.some, fun h=>h⟩

theorem dummy_preconnected {A : V → Prop} (ha : ∃ a, A a)
    (hG : G.Preconnected) : (dummy G A).Preconnected := by
  obtain ⟨a,hA⟩ := ha
  intro u v
  have all (u : Option V) : ∃ p : (dummy G A).Walk none u, True := by
    cases u with
    | none => exact ⟨Walk.nil,trivial⟩
    | some u =>
      obtain ⟨p⟩ := hG a u
      have hh : (dummy G A).Adj none (some a) := hA
      exact ⟨Walk.cons hh (p.map (dummyEmbedding A)),trivial⟩
  obtain ⟨p,_⟩ := all u
  obtain ⟨q,_⟩ := all v
  exact ⟨p.reverse.append q⟩

section Degree
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (A : V → Prop) [DecidablePred A]

omit [DecidableRel G.Adj] in
theorem dummy_degree_none :
    letI : DecidableRel (dummy G A).Adj := Classical.decRel _
    (dummy G A).degree none = ((univ : Finset V).filter A).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (dummy G A).neighborFinset none = ((univ : Finset V).filter A).image some := by
    ext x
    cases x with
    | none => rw [mem_neighborFinset]; simp [dummy]
    | some x => rw [mem_neighborFinset]; simp [dummy]
  rw [h,card_image_of_injective _ (Option.some_injective V)]

theorem dummy_degree_some (v : V) :
    letI : DecidableRel (dummy G A).Adj := Classical.decRel _
    (dummy G A).degree (some v) = G.degree v + if A v then 1 else 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← G.card_neighborFinset_eq_degree]
  let S := (G.neighborFinset v).image some
  have hs : S.card = (G.neighborFinset v).card := card_image_of_injective _ (Option.some_injective V)
  have hn : none ∉ S := by simp [S]
  by_cases h : A v
  · have hr : (dummy G A).neighborFinset (some v) = insert none S := by
      ext x; rw [mem_neighborFinset]; cases x <;> simp [mem_neighborFinset,S,dummy,h]
    rw [hr,card_insert_of_notMem hn,hs,ite_eq_left h]
  · have hr : (dummy G A).neighborFinset (some v) = S := by
      ext x; rw [mem_neighborFinset]; cases x <;> simp [mem_neighborFinset,S,dummy,h]
    rw [hr,hs,ite_eq_right h,Nat.add_zero]

theorem all_even_dummy_odd :
    letI : DecidableRel (dummy G (fun v=> Odd (G.degree v))).Adj := Classical.decRel _
    ∀ v, Even ((dummy G (fun v=> Odd (G.degree v))).degree v) := by
  classical
  intro u
  cases u with
  | none =>
    rw [dummy_degree_none]
    exact G.even_card_odd_degree_vertices
  | some u =>
    rw [dummy_degree_some]
    by_cases h : Odd (G.degree u)
    · rw [ite_eq_left h,Nat.even_add_one]
      exact (Nat.not_even_iff_odd).mpr h
    · rw [ite_eq_right h,Nat.add_zero]
      exact (Nat.not_odd_iff_even).mp h
end Degree

variable (G) (A : V → Prop)

/-- A segment starting at a finite vertex and stopping immediately
before the first visit to the dummy vertex. -/
structure UntilDummy {u : V} (p : (dummy G A).Walk (some u) none) where
  tailVertex : V
  trail : G.Walk u tailVertex
  rest : (dummy G A).Walk none none
  boundary : A tailVertex
  edges_eq : p.edges =
    trail.edges.map (Sym2.map some) ++ s(some tailVertex,none)::rest.edges

def splitUntilDummy : {u : V} → (p : (dummy G A).Walk (some u) none) → UntilDummy G A p
  | u, Walk.cons' _ none _ h tail => ⟨u, Walk.nil, tail, h, rfl⟩
  | _, Walk.cons' _ (some v) _ h tail =>
    let s := splitUntilDummy tail
    ⟨s.tailVertex, Walk.cons h s.trail, s.rest, s.boundary, by
      rw [edges_cons,s.edges_eq]
      rfl⟩

/-- An endpoint-typed walk in the original graph, before checking trailness. -/
structure WalkBlock (G : SimpleGraph V) where
  u : V
  v : V
  walk : G.Walk u v

def WalkBlock.liftedEdges (w : WalkBlock G) : List (Sym2 (Option V)) :=
  s(none,some w.u) :: w.walk.edges.map (Sym2.map some) ++ [s(some w.v,none)]

private theorem dummy_loop_blocks (p : (dummy G A).Walk none none) :
    ∃ Q : List (WalkBlock G), p.edges = Q.flatMap (WalkBlock.liftedEdges G) := by
  classical
  induction heq : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases p with
    | nil => exact ⟨[],rfl⟩
    | @cons _ u _ h rest =>
      cases u with
      | none => exact False.elim h
      | some u =>
        let w := splitUntilDummy G A rest
        have we := w.edges_eq
        have hl := congrArg List.length we
        simp only [List.length_append,List.length_map,List.length_cons,
          Walk.length_edges] at hl
        have hr : w.rest.length < n := by
          rw [←heq,Walk.length_cons]
          omega
        obtain ⟨Q,hQ⟩ := ih w.rest.length hr w.rest rfl
        have hE : rest.edges =
            w.trail.edges.map (Sym2.map some) ++ s(some w.tailVertex,none)::w.rest.edges := we
        refine ⟨⟨u,w.tailVertex,w.trail⟩::Q,?_⟩
        simp only [edges_cons,List.flatMap_cons,WalkBlock.liftedEdges,List.cons_append,
          List.append_assoc,List.nil_append]
        rw [hE,hQ]

/-- When a connected graph has an odd-degree vertex, its original and
odd-vertex incident dummy edges give a single exact trail block encoding. -/
theorem exists_open_blocks [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hcon : G.Preconnected) (hodd : ∃ a, Odd (G.degree a)) :
    ∃ Q : List (WalkBlock G),
      (Q.flatMap (WalkBlock.liftedEdges G)).Nodup ∧
      ∀ e : Sym2 (Option V), e ∈ Q.flatMap (WalkBlock.liftedEdges G) ↔
        e ∈ (dummy G (fun v=>Odd (G.degree v))).edgeSet := by
  classical
  let H := dummy G (fun v=>Odd (G.degree v))
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hEven : ∀ v, Even (H.degree v) := all_even_dummy_odd
  obtain ⟨p,hp⟩ := exists_eulerian H (dummy_preconnected hodd hcon) none none
    (fun v=>⟨fun _ h=> (h rfl).elim,fun _=> hEven v⟩)
  obtain ⟨Q,hQ⟩ := dummy_loop_blocks G _ p
  use Q
  rw [←hQ]
  exact ⟨hp.isTrail.edges_nodup,fun _=>hp.mem_edges_iff⟩

end AntimagicResearch.RegularEuler


namespace AntimagicResearch.RegularEuler

open SimpleGraph SimpleGraph.Walk
variable {V : Type*} (G : SimpleGraph V)

private theorem image_edge_not_dummy (e : Sym2 V) :
    none ∉ Sym2.map (Option.some : V → Option V) e := by
  simp [Sym2.mem_map]

private theorem original_edge_mem_block (e : Sym2 V) (w : WalkBlock G) :
    Sym2.map some e ∈ w.liftedEdges G ↔ e ∈ w.walk.edges := by
  have h₁ : Sym2.map (Option.some : V → Option V) e ≠ s(none,some w.u) := by
    intro h
    exact image_edge_not_dummy e (h.symm ▸ Sym2.mem_mk_left _ _)
  have h₂ : Sym2.map (Option.some : V → Option V) e ≠ s(some w.v,none) := by
    intro h
    exact image_edge_not_dummy e (h.symm ▸ Sym2.mem_mk_right _ _)
  simp [WalkBlock.liftedEdges,h₁,h₂,List.mem_map,
    (Sym2.map.injective (Option.some_injective V)).eq_iff]

private theorem endpoint_edge_mem_block (v : V) (w : WalkBlock G) :
    s(none,some v) ∈ w.liftedEdges G ↔ v ∈ [w.u,w.v] := by
  have h : s(none,some v) ∉ w.walk.edges.map (Sym2.map some) := by
    intro hh
    obtain ⟨e,_,he⟩ := List.mem_map.mp hh
    exact image_edge_not_dummy e (he.symm ▸ Sym2.mem_mk_left _ _)
  simp [WalkBlock.liftedEdges,h,Sym2.eq,eq_comm]

/-- Edge partition (no multiplicities) into open trails in a connected
component with odd vertices. The flattened endpoint list is exactly the
odd-degree set, with each vertex occurring only once. -/
theorem exists_open_trail_partition [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : G.Preconnected) (hodd : ∃ a, Odd (G.degree a)) :
    ∃ Q : List (WalkBlock G),
      (Q.flatMap (fun w=>w.walk.edges)).Nodup ∧
      (∀ e : Sym2 V, e ∈ Q.flatMap (fun w=>w.walk.edges) ↔ e ∈ G.edgeSet) ∧
      (Q.flatMap (fun w=>[w.u,w.v])).Nodup ∧
      (∀ v, v ∈ Q.flatMap (fun w=>[w.u,w.v]) ↔ Odd (G.degree v)) ∧
      ∀ w ∈ Q, w.u ≠ w.v ∧ w.walk.IsTrail := by
  obtain ⟨Q,hQ,hC⟩ := exists_open_blocks G hG hodd
  have hn := List.nodup_flatMap.mp hQ
  have inner (w : WalkBlock G) (hw : w∈Q) : w.walk.edges.Nodup := by
    have h := hn.1 w hw
    change (s(none,some w.u) :: w.walk.edges.map (Sym2.map some) ++ [s(some w.v,none)]).Nodup at h
    exact List.Nodup.of_map _ ((List.nodup_cons.mp h).2.of_append_left)
  have distinct (w : WalkBlock G) (hw : w∈Q) : w.u ≠ w.v := by
    have h := hn.1 w hw
    change (s(none,some w.u) :: w.walk.edges.map (Sym2.map some) ++ [s(some w.v,none)]).Nodup at h
    intro he
    apply (List.nodup_cons.mp h).1
    have hh : s(none,some w.u) = s(some w.v,none) :=
      (congrArg (fun u : V=>s(none,some u)) he).trans Sym2.eq_swap
    exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr hh))
  refine ⟨Q,List.nodup_flatMap.mpr ⟨inner,?_⟩,?_,List.nodup_flatMap.mpr ⟨?_,?_⟩,?_,?_⟩
  · apply hn.2.imp
    intro a b h e he ha
    exact h ((original_edge_mem_block G e a).mpr he) ((original_edge_mem_block G e b).mpr ha)
  · intro e
    calc
      _ ↔ Sym2.map some e ∈ Q.flatMap (WalkBlock.liftedEdges G) := by
        simp only [List.mem_flatMap,original_edge_mem_block]
      _ ↔ Sym2.map some e ∈ (dummy G (fun v=>Odd (G.degree v))).edgeSet := hC _
      _ ↔ _ := by induction e using Sym2.inductionOn with
                  | _ a b => rfl
  · intro w hw
    simpa using distinct w hw
  · apply hn.2.imp
    intro a b h v hv ha
    exact h ((endpoint_edge_mem_block G v a).mpr hv) ((endpoint_edge_mem_block G v b).mpr ha)
  · intro v
    calc
      _ ↔ s(none,some v) ∈ Q.flatMap (WalkBlock.liftedEdges G) := by
        simp only [List.mem_flatMap,endpoint_edge_mem_block]
      _ ↔ _ := hC _
  · intro w hw
    refine ⟨distinct w hw,?_⟩
    rw [isTrail_def]
    exact inner w hw

end AntimagicResearch.RegularEuler
