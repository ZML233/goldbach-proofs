import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.Leaf
import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.Model
import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.Peak

theorem Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let cycleSpiderGraph : ∀ (r t : ℕ) (b : Fin t → ℕ),
      SimpleGraph (Fin r ⊕ (Σ i : Fin t, Fin (b i))) :=
    fun r t b =>
      SimpleGraph.fromRel fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => (u.1 + 1) % r = v.1
        | Sum.inl u, Sum.inr ⟨_, s⟩ => u.1 = 0 ∧ s.1 = 0
        | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
        | _, _ => False
  let IsLeafDominated : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      G.Connected ∧ 3 ≤ Fintype.card V ∧
      ∀ v : V, 2 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1
  let IsCycleSpider : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (r t : ℕ) (b : Fin t → ℕ),
        3 ≤ r ∧ 1 ≤ t ∧ (∀ i : Fin t, 1 ≤ b i) ∧
        Nonempty (G ≃g cycleSpiderGraph r t b)
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsLeafDominated G → IsAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsCycleSpider G → IsAntimagic G)) := by
  classical
  dsimp only
  constructor
  · intro V ft eq G dec h
    exact LeafCyclePeel.leaf_case G h.1 h.2.1 h.2.2
  · intro V ft eq G dec h
    obtain ⟨r,t,b,hr,ht,hb,⟨e⟩⟩:=h
    let c:=LeafCyclePeel.root b hr
    let z:=LeafCyclePeel.last b hr
    let T:=LeafCyclePeel.Tree b hr
    have tree : T.IsTree := LeafCyclePeel.tree_parent T (some c) (LeafCyclePeel.parent b hr)
      (LeafCyclePeel.actual b hr) (LeafCyclePeel.depth b) (LeafCyclePeel.descending b hr)
    obtain ⟨f,good,peak⟩:=LeafCyclePeel.tree_peak T tree (some c)
      (LeafCyclePeel.central b hr ht hb) (LeafCyclePeel.branches b hr)
    have model := LeafCyclePeel.fold_label (LeafCyclePeel.Model b) c z (LeafCyclePeel.link b hr) f good peak
    exact AntimagicCSE.isAntimagicG_of_iso e.symm model
