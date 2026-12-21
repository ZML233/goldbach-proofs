import Mathlib
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Common
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Spiders
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.EvenDegPath
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Caterpillars

theorem Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsCaterpillar : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∀ v : V, 2 ≤ G.degree v →
        (Finset.univ.filter (fun u : V => G.Adj v u ∧ 2 ≤ G.degree u)).card ≤ 2
  let IsSpider : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      (Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤ 1
  let IsEvenDegPath : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      (∀ v : V, G.degree v % 2 = 0 →
        (Finset.univ.filter (fun u : V => G.Adj v u ∧ G.degree u % 2 = 0)).card ≤ 2) ∧
      2 * (Finset.univ.filter (fun v : V => G.degree v % 2 = 0)).card ≤
        (∑ v ∈ Finset.univ.filter (fun v : V => G.degree v % 2 = 0),
          (Finset.univ.filter (fun u : V => G.Adj v u ∧ G.degree u % 2 = 0)).card) + 2
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTree → 3 ≤ Fintype.card V →
    (IsCaterpillar G ∨ IsSpider G ∨ IsEvenDegPath G) →
    IsAntimagic G) := by
  intro IsAntimagic IsCaterpillar IsSpider IsEvenDegPath V _ _ G _ ht hn hcase
  rcases hcase with hcat | hsp | heven
  · exact AntimagicCSE.caterpillar_antimagic ht hn hcat
  · obtain ⟨f, hf⟩ := AntimagicCSE.spider_strongly_antimagic (Fintype.card V) V G rfl ht hn hsp
    exact ⟨f, hf.1, hf.2.1⟩
  · exact AntimagicCSE.evenDegPath_antimagic ht hn heven.1 heven.2
