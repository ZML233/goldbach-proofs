import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenFinish
import Conjectures.AntimagicGraphs.RegularGraphsComplete.OddVertexGroups

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular AntimagicResearch.RegularOdd
noncomputable section
namespace Context
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k)

theorem rest_vertices (i : ℕ) (Q : List (Trail (D.restGraph i))) (z : V)
    (hQ : ∀ e, e∈bag (D.restGraph i) Q ↔ e∈(D.restGraph i).edgeSet) :
    (vertexTrailEdges z Q).toFinset=D.scheme.trailInc i z := by
  classical
  ext e
  simp only [vertexTrailEdges,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,hQ,
    Scheme.trailInc,mem_inter,mem_incidenceFinset]
  rw [D.rest_edgeSet i]
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨⟨Scheme.cross_to_edgeSet i (D.scheme.mem_evenRestEdges.mp h).1,hz⟩,h⟩
  · rintro ⟨⟨_,hz⟩,h⟩
    exact ⟨h,hz⟩

theorem rest_bag_len (hC : G.Connected) (i : LayersIndex V) (Q : List (Trail (D.restGraph i.val)))
    (hN : (bag (D.restGraph i.val) Q).Nodup)
    (hQ : ∀ e, e∈bag (D.restGraph i.val) Q ↔ e∈(D.restGraph i.val).edgeSet) :
    (bag (D.restGraph i.val) Q).length = D.num hC i.val := by
  classical
  have h : (bag (D.restGraph i.val) Q).toFinset = D.scheme.evenRestEdges i.val := by
    ext e
    rw [List.mem_toFinset,hQ,D.rest_edgeSet]
    rfl
  rw [← List.toFinset_card_of_nodup hN,h,D.rest_card hC i]

theorem rest_bag_nodup_trails (i : ℕ) (Q : List (Trail (D.restGraph i)))
    (hN : (bag (D.restGraph i) Q).Nodup) : Q.Nodup := by
  induction Q with
  | nil => simp
  | cons t Q ih =>
    change (t.p.edges ++ bag (D.restGraph i) Q).Nodup at hN
    rcases List.nodup_append.mp hN with ⟨_,ha,hb⟩
    apply List.nodup_cons.mpr
    refine ⟨fun ht => ?_,ih ha⟩
    have H : 0 < t.p.edges.length := by
      rw [Walk.length_edges]
      exact Walk.not_nil_iff_lt_length.mp t.notNil
    obtain ⟨e,he⟩ := List.length_pos_iff_exists_mem.mp H
    exact hb e he e (List.mem_flatMap.mpr ⟨t,ht,he⟩) rfl

theorem rest_neighbors (i : ℕ) {a b : V} (h : (D.restGraph i).Adj a b) :
    (a∈layer G root (i+1) ∧ b∈layer G root i) ∨
      (b∈layer G root (i+1) ∧ a∈layer G root i) := by
  have hr : s(a,b)∈D.scheme.evenRestEdges i := (D.restAdj_iff i a b).mp h
  rcases cross_bipart G root i (D.scheme.mem_evenRestEdges.mp hr).1 with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inr ⟨hb,ha⟩
  · exact Or.inl ⟨hb,ha⟩
end Context
end
end AntimagicResearch.RegularEven
