import Mathlib.Combinatorics.SimpleGraph.Trails

namespace AntimagicResearch.RegularOdd
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Open a closed trail by swapping the first edge out of a chosen vertex
with a fresh reserved edge.  The replacement is an open trail, and the
edge list together with the reserved edge is unchanged up to permutation. -/
theorem rotate_drop_replace {x u v : V} (c : G.Walk x x)
    (hc : c.IsTrail) (hnil : ¬c.Nil) (hu : u ∈ c.support)
    (hv : G.Adj u v) (hfresh : s(u,v) ∉ c.edges) :
    ∃ w, G.Adj u w ∧ w ≠ v ∧ ∃ p : G.Walk w v, p.IsTrail ∧
      (s(u,w) :: p.edges).Perm (s(u,v) :: c.edges) := by
  have hr : ¬ (c.rotate u hu).Nil := by simpa using hnil
  obtain ⟨w,hw,q,hq⟩ := Walk.not_nil_iff.mp hr
  have hper := (c.rotate_edges u hu).perm
  rw [hq,Walk.edges_cons] at hper
  have htr := hc.rotate hu
  rw [hq,Walk.isTrail_cons] at htr
  have hf : s(u,v) ∉ s(u,w) :: q.edges := fun h => hfresh (hper.mem_iff.mp h)
  have hne : w ≠ v := fun hwv => hf (by simp [hwv])
  have hf' : s(u,v) ∉ q.edges := fun h => hf (by simp [h])
  refine ⟨w,hw,hne,q.concat hv,htr.1.concat hv hf',?_⟩
  rw [Walk.edges_concat, List.concat_eq_append]
  change List.Perm ((s(u,w) :: q.edges) ++ [s(u,v)]) (s(u,v) :: c.edges)
  exact (List.perm_append_comm (l₁ := s(u,w) :: q.edges) (l₂ := [s(u,v)])).trans
    (hper.cons s(u,v))

theorem graft_closed {x u v : V} (c : G.Walk x x) (p : G.Walk u v)
    (hc : c.IsTrail) (hp : p.IsTrail) (hv : v ∈ c.support)
    (hd : p.edges.Disjoint c.edges) :
    ∃ q : G.Walk u v, q.IsTrail ∧ q.edges.Perm (p.edges ++ c.edges) := by
  have hper := (c.rotate_edges v hv).perm
  have hd' : p.edges.Disjoint (c.rotate v hv).edges :=
    fun _ he hf => hd he (hper.mem_iff.mp hf)
  refine ⟨p.append (c.rotate v hv), (Walk.isTrail_append ..).mpr ⟨hp,hc.rotate hv,hd'⟩,?_⟩
  rw [Walk.edges_append]
  exact hper.append_left p.edges

end AntimagicResearch.RegularOdd
