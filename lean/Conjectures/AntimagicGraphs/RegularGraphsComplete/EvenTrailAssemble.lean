import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenTrailBridge
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenTrailAccounts

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular AntimagicResearch.RegularOdd
noncomputable section
namespace Context
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k)

theorem label_classified (hC : G.Connected) (i : LayersIndex V)
    (Q : List (Trail (D.restGraph i.val))) (Bad : Trail (D.restGraph i.val) → Prop) [DecidablePred Bad]
    (hN : (bag (D.restGraph i.val) Q).Nodup)
    (hQ : ∀ e, e∈bag (D.restGraph i.val) Q ↔ e∈(D.restGraph i.val).edgeSet)
    (hEnd : ∀ z, ∀ t∈Q, ∀ t'∈Q, t.End _ z → t'.End _ z → t=t')
    (hBad : ∀ t∈Q, Bad t → t.first=t.last ∧ t.first∈layer G root (i.val+1))
    (hCompat : ∀ u : Far G root i.val, ∀t∈Q,u.val∈t.p.support →
      (Bad t ↔ (D.slices i.val).links.Bad (D.slices i.val).sigma k u))
    (hStart : ∀t∈Q,t.first=t.last → ¬Bad t →
      D.restDegree i.val t.first < 2*k ∨
      ∃ u : Far G root i.val, u.val=t.first ∧ ¬(D.slices i.val).links.Used u) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f (↑(D.scheme.evenRestEdges i.val) : Set (Sym2 V))
      (Set.Icc (D.lo hC i.val+1) (D.hi hC i.val)) ∧ D.AdditiveRestAccounts hC i f := by
  classical
  let U : Set V := ↑(layer G root (i.val+1))
  let W : Set V := ↑(layer G root i.val)
  have hUW : Disjoint U W := AntimagicResearch.Regular.layer_disjoint G root (by omega)
  let B := D.lo hC i.val
  let b := D.num hC i.val
  have hB : ∀ {x y}, (D.restGraph i.val).Adj x y → (x∈U ∧ y∈W) ∨ (y∈U ∧ x∈W) :=
    fun {_ _} h => D.rest_neighbors i.val h
  have hl : B+1+(bag (D.restGraph i.val) Q).length=B+b+1 := by
    rw [D.rest_bag_len hC i Q hN hQ]
    change B+1+b=B+b+1
    omega
  obtain ⟨f,hf,hg⟩ := label_trails U W hUW hB Q Bad (B+1) (B+b) (by omega) hl hN hBad
  have EQ : trailSet Q = ↑(D.scheme.evenRestEdges i.val) := by
    ext e
    change e∈bag (D.restGraph i.val) Q ↔ e∈D.scheme.evenRestEdges i.val
    rw [hQ,D.rest_edgeSet]
    rfl
  have N := D.rest_bag_nodup_trails i.val Q hN
  refine ⟨f,EQ ▸ hf, ?_, ?_⟩
  · intro u
    have hv : u.val∈U := u.prop
    have hdeg (hb : (D.slices i.val).links.Bad (D.slices i.val).sigma k u) :
        (vertexTrailEdges u.val Q).toFinset.card=2*k := by
      rw [D.rest_vertices i.val Q u.val hQ,← D.rest_degree_eq_trailInc]
      exact ((D.bad_on_restGraph i.val u).mp hb).1 _ SimpleGraph.Reachable.rfl
    have hs (t : Trail (D.restGraph i.val)) (ht : t∈Q) (h₁ : t.first=u.val) (h₂ : t.last=u.val)
        (hb : ¬ Bad t) :
        (vertexTrailEdges u.val Q).toFinset.card < 2*k ∨ ¬(D.slices i.val).links.Used u := by
      rcases hStart t ht (h₁.trans h₂.symm) hb with m|⟨u',hu',nu⟩
      · rw [D.rest_vertices i.val Q u.val hQ,← D.rest_degree_eq_trailInc]
        exact Or.inl (h₁ ▸ m)
      · have E : u'=u := Subtype.ext (hu'.trans h₁)
        exact Or.inr (E ▸ nu)
    have H := far_trail_account U u.val hv Q Bad B b k f
      (¬(D.slices i.val).links.Used u) ((D.slices i.val).links.Bad (D.slices i.val).sigma k u)
      N hN (hEnd u.val) hf.mapsTo hg hBad (hCompat u) hdeg hs
    rw [D.rest_vertices i.val Q u.val hQ] at H
    exact H
  · intro v
    have hv : v.val∉U := fun hp => Set.disjoint_left.mp hUW hp v.prop
    have hs (t : Trail (D.restGraph i.val)) (ht : t∈Q) (h₁ : t.first=v.val) (h₂ : t.last=v.val)
        (hb : ¬ Bad t) : (vertexTrailEdges v.val Q).toFinset.card < 2*k := by
      rcases hStart t ht (h₁.trans h₂.symm) hb with m|⟨u',hu',_⟩
      · rw [D.rest_vertices i.val Q v.val hQ,← D.rest_degree_eq_trailInc]
        exact h₁ ▸ m
      · exact (hv ((hu'.trans h₁) ▸ u'.prop)).elim
    have H := near_trail_account U v.val hv Q Bad B b k f N hN (hEnd v.val)
      hf.mapsTo (fun t ht => (hg t ht).1) hBad hs
    rw [D.rest_vertices i.val Q v.val hQ] at H
    exact H

end Context
end
end AntimagicResearch.RegularEven
