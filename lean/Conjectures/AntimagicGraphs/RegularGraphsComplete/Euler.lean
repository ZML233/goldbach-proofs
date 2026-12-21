import Mathlib

namespace AntimagicResearch.RegularEuler

open SimpleGraph Finset
open SimpleGraph.Walk

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem trail_length_le {x y : V} (p : G.Walk x y) (ht : p.IsTrail) :
    p.length ≤ G.edgeFinset.card := by
  have hs : ht.edgesFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (by simpa using he))
  have hh := card_le_card hs
  change p.edges.length ≤ G.edgeFinset.card at hh
  rwa [length_edges] at hh

/-- A longest trail with prescribed start; the other endpoint is free. -/
theorem maximalTrail (x : V) :
    ∃ (y : V) (p : G.Walk x y), p.IsTrail ∧
      ∀ (z : V) (q : G.Walk x z), q.IsTrail → q.length ≤ p.length := by
  classical
  let P (n : ℕ) : Prop := ∃ (y : V) (p : G.Walk x y), p.IsTrail ∧ p.length = n
  have hz : P 0 := ⟨x,Walk.nil,by simp⟩
  obtain ⟨y,p,ht,he⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le G.edgeFinset.card) hz
  refine ⟨y,p,ht,?_⟩
  intro z q hq
  rw [he]
  exact Nat.le_findGreatest (trail_length_le G q hq) ⟨z,q,hq,rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem maximal_ends {x y : V} (p : G.Walk x y) (ht : p.IsTrail)
    (hmax : ∀ (z : V) (q : G.Walk x z), q.IsTrail → q.length ≤ p.length) :
    ∀ z, G.Adj y z → s(y,z) ∈ p.edges := by
  intro z h
  by_contra he
  have ht' : (p.concat h).IsTrail := ht.concat h he
  have hb := hmax z (p.concat h) ht'
  rw [length_concat] at hb
  omega

private def usedAt {x y : V} {p : G.Walk x y} (ht : p.IsTrail) (v : V) : Finset (Sym2 V) :=
  ht.edgesFinset.filter (fun e=>v ∈ e)

private theorem usedAt_subset {x y v : V} {p : G.Walk x y} (ht : p.IsTrail) :
    usedAt G ht v ⊆ G.incidenceFinset v := by
  intro e he
  have hh := mem_filter.mp he
  exact mem_incidenceFinset.mpr ⟨p.edges_subset_edgeSet (by simpa using hh.1),hh.2⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem card_usedAt {x y : V} {p : G.Walk x y} (ht : p.IsTrail) (v : V) :
    (usedAt G ht v).card = p.edges.countP (fun e=>v ∈ e) := by
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  rfl

private theorem terminal_degree {x y : V} (p : G.Walk x y) (ht : p.IsTrail)
    (h : ∀ z, G.Adj y z → s(y,z) ∈ p.edges) :
    G.degree y = (usedAt G ht y).card := by
  rw [← G.card_incidenceFinset_eq_degree]
  congr 1
  apply Subset.antisymm (fun e he => ?_) (usedAt_subset G ht)
  have hm := mem_incidenceFinset.mp he
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hm.2
  exact mem_filter.mpr ⟨by simpa using h z hm.1, by simp⟩

/-- If every degree is even, a longest trail returns to its prescribed start.
When there is an incident edge the trail is nonempty. -/
theorem closedTrail (x : V) (heven : ∀ y, Even (G.degree y))
    (hpos : ∃ z, G.Adj x z) :
    ∃ p : G.Walk x x, p.IsTrail ∧ 0 < p.length := by
  obtain ⟨y,p,ht,hm⟩ := maximalTrail G x
  have he := heven y
  rw [terminal_degree G p ht (maximal_ends G p ht hm),card_usedAt G ht] at he
  have hy : y = x := by
    by_contra hn
    exact ((ht.even_countP_edges_iff y).mp he (fun h=>hn h.symm)).2 rfl
  subst y
  obtain ⟨z,hz⟩ := hpos
  have hmax := hm z hz.toWalk (by simp [SimpleGraph.Adj.toWalk])
  refine ⟨p,ht,?_⟩
  exact Nat.succ_le_iff.mp (by simpa using hmax)

private theorem residual_incidence {x y : V} {p : G.Walk x y} (ht : p.IsTrail) (v : V) :
    letI : DecidableRel (G.deleteEdges (ht.edgesFinset : Set (Sym2 V))).Adj := Classical.decRel _
    (G.deleteEdges (ht.edgesFinset : Set (Sym2 V))).incidenceFinset v =
      G.incidenceFinset v \ usedAt G ht v := by
  classical
  ext e
  simp only [mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq, edgeSet_deleteEdges,Set.mem_sdiff, SetLike.mem_coe,
    mem_sdiff,usedAt,mem_filter]
  tauto

theorem even_residual {x y : V} {p : G.Walk x y} (ht : p.IsTrail)
    (heven : ∀ v, Even (G.degree v) ↔ x ≠ y → v ≠ x ∧ v ≠ y) :
    letI : DecidableRel (G.deleteEdges (ht.edgesFinset : Set (Sym2 V))).Adj := Classical.decRel _
    ∀ v, Even ((G.deleteEdges (ht.edgesFinset : Set (Sym2 V))).degree v) := by
  classical
  intro v
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, residual_incidence G ht,
    card_sdiff_of_subset (usedAt_subset G ht),G.card_incidenceFinset_eq_degree,card_usedAt G ht]
  have hEQ := (heven v).trans (ht.even_countP_edges_iff v).symm
  have hs := card_le_card (usedAt_subset (v:=v) G ht)
  rw [G.card_incidenceFinset_eq_degree,card_usedAt G ht] at hs
  simp only [Nat.even_iff] at hEQ ⊢
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem closedUnderWalk (S : Set V) (hc : ∀ u v, u∈S → G.Adj u v → v∈S)
    {a b : V} (q : G.Walk a b) (ha : a∈S) : b∈S := by
  induction q with
  | nil => exact ha
  | cons he q ih => exact ih (hc _ _ ha he)

private theorem missing_at_support {x y : V} (hcon : G.Preconnected) (p : G.Walk x y)
    (hmiss : ∃ e ∈ G.edgeSet, e ∉ p.edges) :
    ∃ u ∈ p.support, ∃ v, G.Adj u v ∧ s(u,v) ∉ p.edges := by
  classical
  by_contra h
  push Not at h
  have hstep (u v : V) (hu : u ∈ p.support) (he : G.Adj u v) : v ∈ p.support :=
    p.snd_mem_support_of_mem_edges (h u hu v he)
  obtain ⟨e,he,hn⟩ := hmiss
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨q⟩ := hcon x a
    exact hn (h a (closedUnderWalk G {w | w ∈ p.support} hstep q (by simp)) b he)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem splice {x y u : V} (p : G.Walk x y) (q : G.Walk u u)
    (hu : u ∈ p.support) (hp : p.IsTrail) (hq : q.IsTrail)
    (hdisj : p.edges.Disjoint q.edges) :
    ∃ r : G.Walk x y, r.IsTrail ∧ r.length = p.length + q.length := by
  let a := p.takeUntil u hu
  let b := p.dropUntil u hu
  have hab : a.append b = p := p.take_spec hu
  have hpair := (isTrail_append a b).mp (hab.symm ▸ hp)
  have hA : a.edges.Disjoint q.edges := fun e he hq => hdisj (p.edges_takeUntil_subset_edges hu he) hq
  have hB : q.edges.Disjoint b.edges := fun _ hq he => hdisj (p.edges_dropUntil_subset_edges hu he) hq
  refine ⟨a.append (q.append b), (isTrail_append a _).mpr
    ⟨hpair.1,(isTrail_append q b).mpr ⟨hq,hpair.2.1,hB⟩,?_⟩,?_⟩
  · intro e he hh
    rcases List.mem_append.mp (by simpa only [edges_append] using hh) with hh|hh
    · exact hA he hh
    · exact hpair.2.2 he hh
  · have hlen := congrArg Walk.length hab
    simp only [length_append] at hlen ⊢
    omega

/-- Euler existence with all even degrees if the endpoints coincide, or
with exactly two odd vertices if the prescribed endpoints differ. -/
theorem exists_eulerian (hcon : G.Preconnected) (x y : V)
    (heven : ∀ v, Even (G.degree v) ↔ x ≠ y → v ≠ x ∧ v ≠ y) :
    ∃ p : G.Walk x y, p.IsEulerian := by
  classical
  obtain ⟨z,p,ht,hm⟩ := maximalTrail G x
  have hz : z=y := by
    have he := heven z
    rw [terminal_degree G p ht (maximal_ends G p ht hm),card_usedAt G ht,
      ht.even_countP_edges_iff] at he
    by_contra hn
    by_cases hx : x=z
    · have hn' : x≠y := by intro e; exact hn (hx.symm.trans e)
      exact ((he.mp (by simp [hx])) hn').1 hx.symm
    · have hv : Even (G.degree z) := (heven z).mpr (fun _=>⟨fun h=>hx h.symm,hn⟩)
      rw [terminal_degree G p ht (maximal_ends G p ht hm),card_usedAt G ht] at hv
      exact ((ht.even_countP_edges_iff z).mp hv hx).2 rfl
  subst z
  refine ⟨p,(isEulerian_iff p).mpr ⟨ht,?_⟩⟩
  intro e he
  by_contra hn
  obtain ⟨u,hu,v,ha,hno⟩ := missing_at_support G hcon p ⟨e,he,hn⟩
  let H := G.deleteEdges (ht.edgesFinset : Set (Sym2 V))
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hh : H.Adj u v := deleteEdges_adj.mpr ⟨ha,by simpa using hno⟩
  obtain ⟨q,hqt,hpos⟩ := closedTrail H u (even_residual G ht heven) ⟨v,hh⟩
  let Q := q.mapLe (G.deleteEdges_le _)
  have hnq : Q.IsTrail := by
    rw [isTrail_def,edges_mapLe_eq_edges]
    exact hqt.edges_nodup
  have hdisj : p.edges.Disjoint Q.edges := by
    intro g hp hq
    have hqm : g ∈ q.edges := by simpa only [Q,edges_mapLe_eq_edges] using hq
    have hr := q.edges_subset_edgeSet hqm
    change g ∈ (G.deleteEdges (ht.edgesFinset : Set (Sym2 V))).edgeSet at hr
    rw [edgeSet_deleteEdges] at hr
    exact hr.2 (by simpa using hp)
  obtain ⟨r,hrt,hrlen⟩ := splice G p Q hu ht hnq hdisj
  have hbound := hm y r hrt
  have hQL : Q.length = q.length := length_mapLe _ _
  omega

end AntimagicResearch.RegularEuler
