import Conjectures.AntimagicGraphs.RegularGraphsComplete.TrailPartition

namespace AntimagicResearch.RegularEuler

open SimpleGraph SimpleGraph.Walk

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- An Eulerian circuit can be based at any vertex of its component
without changing its cyclic edge sequence. -/
theorem rotate_eulerian_at_reachable {u v : V} (p : G.Walk u u) (hp : p.IsEulerian)
    (hReach : G.Reachable u v) :
    ∃ q : G.Walk v v, q.IsEulerian ∧ q.edges.Perm p.edges := by
  classical
  have hv : v ∈ p.support := by
    by_cases e : v=u
    · subst v; simp
    · have hn := hReach.nonempty_neighborSet_right (fun h=>e h.symm)
      have hi : ¬G.IsIsolated v := exists_adj_iff_not_isIsolated.mp
        (by obtain ⟨w,hw⟩ := hn; exact ⟨w,hw⟩)
      exact hp.mem_support_of_not_isIsolated hi
  let q := p.rotate v hv
  have he : q.edges.Perm p.edges := (p.rotate_edges v hv).perm
  refine ⟨q, (isEulerian_iff q).mpr ⟨hp.isTrail.rotate hv,?_⟩,he⟩
  intro e h
  exact he.mem_iff.mpr (hp.mem_edges_iff.mpr h)

open Finset

/-- A connected even-degree component has a singleton Eulerian partition,
based at the designated start. -/
theorem closed_partition_from [Fintype V] [DecidableRel G.Adj]
    (hC : G.Preconnected) (start : V) (even : ∀ u, Even (G.degree u)) :
    ∃ P : TrailPartition G, ∃ w : WalkBlock G, P.blocks=[w] ∧ w.u=start ∧ w.v=start := by
  classical
  obtain ⟨p,hp⟩ := exists_eulerian G hC start start
    (fun v=>⟨fun _ h=>(h rfl).elim,fun _=>even v⟩)
  let w : WalkBlock G := ⟨start,start,p⟩
  refine ⟨⟨[w],?_,?_,?_,?_,?_,?_⟩,w,rfl,rfl,rfl⟩
  · simpa [w] using hp.isTrail.edges_nodup
  · intro e
    simpa [w] using (hp.mem_edges_iff (e:=e))
  · simp [w,WalkBlock.openEnds]
  · intro v
    simpa [w,WalkBlock.openEnds] using even v
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact hp.isTrail
  · intro b hb _
    obtain rfl := List.mem_singleton.mp hb
    exact hp

end AntimagicResearch.RegularEuler
