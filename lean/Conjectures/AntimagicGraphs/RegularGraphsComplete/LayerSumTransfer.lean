import Conjectures.AntimagicGraphs.RegularGraphsComplete.FreeLinks

namespace AntimagicResearch.RegularEven

open SimpleGraph Finset

section ClosedEmbedding
variable {U V : Type*} (G : SimpleGraph V) (e : U ↪ V)


private theorem lift_walk (closed : ∀ u v, G.Adj (e u) v → v∈Set.range e) {x y : V} (p : G.Walk x y) :
    ∀ u : U, e u=x → ∃ v : U, e v=y ∧ (G.comap (e : U → V)).Reachable u v := by
  induction p with
  | nil =>
    intro u hu
    exact ⟨u,hu,Reachable.rfl⟩
  | @cons a b c hab p ih =>
    intro u hu
    have h : G.Adj (e u) b := hu.symm ▸ hab
    obtain ⟨u',hu'⟩ := closed u b h
    obtain ⟨v,hv,hp⟩ := ih u' hu'
    have ha : (G.comap (e : U → V)).Adj u u' := by
      change G.Adj (e u) (e u')
      rwa [hu']
    exact ⟨v,hv,ha.reachable.trans hp⟩

/-- An induced embedding whose range is closed under neighbors preserves
and reflects reachability, even in the presence of outside isolates. -/
theorem comap_reachable_of_closed (closed : ∀ u v, G.Adj (e u) v → v∈Set.range e) (u v : U) :
    (G.comap (e : U → V)).Reachable u v ↔ G.Reachable (e u) (e v) := by
  constructor
  · exact Reachable.map ⟨e,fun h=>h⟩
  · rintro ⟨p⟩
    obtain ⟨v',he,hv⟩ := lift_walk G e closed p u rfl
    exact (e.injective he) ▸ hv

theorem comap_degree_of_closed (closed : ∀ u v, G.Adj (e u) v → v∈Set.range e) [Fintype U] [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [DecidableRel (G.comap (e : U → V)).Adj] (u : U) :
    (G.comap (e : U → V)).degree u = G.degree (e u) := by
  classical
  have hs : ((G.comap (e : U → V)).neighborFinset u).image e = G.neighborFinset (e u) := by
    ext v
    rw [mem_image,mem_neighborFinset]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ((G.comap (e : U → V)).mem_neighborFinset u q).mp hq
    · intro hv
      obtain ⟨q,hq⟩ := closed u v hv
      refine ⟨q,((G.comap (e : U → V)).mem_neighborFinset u q).mpr ?_,hq⟩
      change G.Adj (e u) (e q)
      rwa [hq]
  have hw := congrArg Finset.card hs
  rw [card_image_of_injective _ e.injective,
    SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at hw
  exact hw

end ClosedEmbedding

section Cross
variable {V : Type*} {P Q : Set V} (hPQ : Disjoint P Q)

def sideChart (hPQ : Disjoint P Q) : P ⊕ Q ↪ V where
  toFun := Sum.elim Subtype.val Subtype.val
  inj' := by
    intro a b h
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (Subtype.ext h)
    · have he : a.val=b.val := h
      exact False.elim (Set.disjoint_left.mp hPQ a.prop (he.symm ▸ b.prop))
    · have he : a.val=b.val := h
      exact False.elim (Set.disjoint_left.mp hPQ b.prop (he ▸ a.prop))
    · exact congrArg Sum.inr (Subtype.ext h)

def crossGraph (hPQ : Disjoint P Q) (r : P → Q → Prop) : SimpleGraph V where
  Adj a b := (∃ ha : a∈P, ∃ hb : b∈Q, r ⟨a,ha⟩ ⟨b,hb⟩) ∨
      (∃ hb : b∈P, ∃ ha : a∈Q, r ⟨b,hb⟩ ⟨a,ha⟩)
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨a,b,_⟩|⟨a,b,_⟩
    · exact hPQ.le_bot ⟨a,b⟩
    · exact hPQ.le_bot ⟨a,b⟩⟩

theorem sideChart_closed (r : P → Q → Prop) :
    ∀ u v, (crossGraph hPQ r).Adj (sideChart hPQ u) v → v∈Set.range (sideChart hPQ) := by
  intro u v h
  rcases h with ⟨_,hv,_⟩|⟨hv,_,_⟩
  · exact ⟨Sum.inr ⟨v,hv⟩,rfl⟩
  · exact ⟨Sum.inl ⟨v,hv⟩,rfl⟩

private theorem noPQ (hPQ : Disjoint P Q) {v : V} (hp : v∈P) (hq : v∈Q) : False :=
  hPQ.le_bot ⟨hp,hq⟩

theorem cross_comap_eq (r : P → Q → Prop) :
    (crossGraph hPQ r).comap (sideChart hPQ : P⊕Q↪V) = SliceLinks.bipGraph r := by
  ext a b
  rcases a with a|a <;> rcases b with b|b
  · change ((∃ ha : a.val∈P, ∃ hb : b.val∈Q, r ⟨a.val,ha⟩ ⟨b.val,hb⟩) ∨
      (∃ hb : b.val∈P, ∃ ha : a.val∈Q, r ⟨b.val,hb⟩ ⟨a.val,ha⟩)) ↔ False
    constructor
    · rintro (⟨_,h,_⟩|⟨_,h,_⟩)
      · exact noPQ hPQ b.prop h
      · exact noPQ hPQ a.prop h
    · exact False.elim
  · constructor
    · rintro (⟨_,_,hr⟩|⟨h,_,_⟩)
      · exact hr
      · exact False.elim (noPQ hPQ h b.prop)
    · exact fun h=>Or.inl ⟨a.prop,b.prop,h⟩
  · constructor
    · rintro (⟨h,_,_⟩|⟨_,_,hr⟩)
      · exact False.elim (noPQ hPQ h a.prop)
      · exact hr
    · exact fun h=>Or.inr ⟨b.prop,a.prop,h⟩
  · constructor
    · rintro (⟨h,_,_⟩|⟨h,_,_⟩)
      · exact noPQ hPQ h a.prop
      · exact noPQ hPQ h b.prop
    · exact False.elim

theorem cross_reachable (r : P → Q → Prop) (u v : P ⊕ Q) :
    (SliceLinks.bipGraph r).Reachable u v ↔
      (crossGraph hPQ r).Reachable (sideChart hPQ u) (sideChart hPQ v) := by
  rw [←cross_comap_eq hPQ r]
  exact comap_reachable_of_closed _ _ (sideChart_closed hPQ r) u v

/-- Working with cardinalities of neighbor sets avoids transporting
dependent decidability instances when rewriting by a graph equality. -/
theorem cross_ncard (r : P → Q → Prop) [Fintype V] [Fintype P] [Fintype Q]
    (u : P ⊕ Q) :
    ((SliceLinks.bipGraph r).neighborSet u).ncard =
      ((crossGraph hPQ r).neighborSet (sideChart hPQ u)).ncard := by
  classical
  rw [←cross_comap_eq hPQ r]
  rw [SimpleGraph.ncard_neighborSet,SimpleGraph.ncard_neighborSet]
  exact comap_degree_of_closed _ _ (sideChart_closed hPQ r) u

/-- Identify the cross-slice presentation of a graph from its actual
endpoint partition and cross adjacency. -/
theorem eq_crossGraph (G : SimpleGraph V)
    (hside : ∀ {a b : V}, G.Adj a b → (a∈P ∧ b∈Q) ∨ (b∈P ∧ a∈Q)) :
    G = crossGraph hPQ (fun a b=>G.Adj a.val b.val) := by
  ext a b
  constructor
  · intro h
    rcases hside h with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact Or.inl ⟨ha,hb,h⟩
    · exact Or.inr ⟨hb,ha,h.symm⟩
  · rintro (⟨ha,hb,h⟩|⟨hb,ha,h⟩)
    · exact h
    · exact (show G.Adj b a from h).symm

def crossHom (r : P → Q → Prop) : SliceLinks.bipGraph r →g crossGraph hPQ r where
  toFun := sideChart hPQ
  map_rel' := by
    intro a b h
    change ((crossGraph hPQ r).comap (sideChart hPQ : P⊕Q↪V)).Adj a b
    rwa [cross_comap_eq]

end Cross

end AntimagicResearch.RegularEven
