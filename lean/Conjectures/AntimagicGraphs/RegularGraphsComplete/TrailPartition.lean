import Conjectures.AntimagicGraphs.RegularGraphsComplete.OpenEuler
import Conjectures.AntimagicGraphs.RegularGraphsComplete.ComponentGeometry

namespace AntimagicResearch.RegularEuler

open SimpleGraph SimpleGraph.Walk
variable {V : Type} (G : SimpleGraph V)

def WalkBlock.openEnds [DecidableEq V] (w : WalkBlock G) : List V :=
  if w.u = w.v then [] else [w.u,w.v]

/-- The exact per-component trail partition used by bipartite trail
labeling: open endpoints occur once, and any closed block is Eulerian. -/
structure TrailPartition [Fintype V] [DecidableEq V] [DecidableRel G.Adj] where
  blocks : List (WalkBlock G)
  edges_nodup : (blocks.flatMap (fun w=>w.walk.edges)).Nodup
  edges_cover : ∀ e : Sym2 V, e ∈ blocks.flatMap (fun w=>w.walk.edges) ↔ e ∈ G.edgeSet
  ends_nodup : (blocks.flatMap (WalkBlock.openEnds G)).Nodup
  ends_cover : ∀ v : V, v ∈ blocks.flatMap (WalkBlock.openEnds G) ↔ Odd (G.degree v)
  trails : ∀ w ∈ blocks, w.walk.IsTrail
  closed_whole : ∀ w ∈ blocks, w.u = w.v → w.walk.IsEulerian

theorem connected_trail_partition [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hc : G.Connected) : Nonempty (TrailPartition G) := by
  classical
  by_cases ho : ∃ v, Odd (G.degree v)
  · obtain ⟨W,he,hec,hv,hvc,hT⟩ := exists_open_trail_partition G hc.preconnected ho
    have hh : W.flatMap (WalkBlock.openEnds G) = W.flatMap (fun w=>[w.u,w.v]) := by
      apply List.flatMap_congr
      intro w hw
      exact ite_eq_right (hT w hw).1
    exact ⟨⟨W,he,hec,hh.symm ▸ hv,fun v=>by rw [hh]; exact hvc v,fun w hw=>(hT w hw).2,
      fun w hw e=>((hT w hw).1 e).elim⟩⟩
  · obtain ⟨x⟩ := hc.nonempty
    have ev (v : V) : Even (G.degree v) := Nat.not_odd_iff_even.mp (fun h=>ho ⟨v,h⟩)
    obtain ⟨p,hp⟩ := exists_eulerian G hc.preconnected x x
      (fun v=>⟨fun _ h=>(h rfl).elim,fun _=>ev v⟩)
    let w : WalkBlock G := ⟨x,x,p⟩
    refine ⟨⟨[w],?_,?_,?_,?_,?_,?_⟩⟩
    · simpa [w] using hp.isTrail.edges_nodup
    · intro e
      simpa [w] using (hp.mem_edges_iff (e:=e))
    · simp [w,WalkBlock.openEnds]
    · intro v
      simpa [w,WalkBlock.openEnds] using ev v
    · intro b hb
      obtain rfl := List.mem_singleton.mp hb
      exact hp.isTrail
    · intro b hb _
      obtain rfl := List.mem_singleton.mp hb
      exact hp

/-- Reusable whole-graph statement: choose a validated partition on every
component; its endpoint parity is the degree parity in the original graph. -/
theorem component_trail_partition [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (C : G.ConnectedComponent) [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj] :
    ∃ P : TrailPartition C.toSimpleGraph,
      ∀ v : C, v ∈ P.blocks.flatMap (WalkBlock.openEnds C.toSimpleGraph) ↔ Odd (G.degree v.val) := by
  obtain ⟨P⟩ := connected_trail_partition C.toSimpleGraph C.connected_toSimpleGraph
  refine ⟨P,?_⟩
  intro v
  exact (P.ends_cover v).trans (by
    rw [AntimagicResearch.Regular.comp_degree G C v])

end AntimagicResearch.RegularEuler
