import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.AntimagicBase
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.PathsCycles
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.StarComplete

open SimpleGraph AntimagicResearch

theorem Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact
    (∀ (V : Type) (fV₁ fV₂ : Fintype V) (dV₁ dV₂ : DecidableEq V) (G : SimpleGraph V)
        (dG₁ dG₂ : DecidableRel G.Adj),
      (@IsAntimagic V fV₁ dV₁ G dG₁ ↔ @IsAntimagic V fV₂ dV₂ G dG₂)) ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj],
      Nonempty (G ≃g H) → (IsAntimagic G ↔ IsAntimagic H)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected →
      (((3 ≤ Fintype.card V ∨ Fintype.card V = 1) ↔ Fintype.card V ≠ 2) ∧
       (Fintype.card V ≠ 2 ↔ ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V ≤ 1 → IsAntimagic G) ∧
    (¬ IsAntimagic (⊤ : SimpleGraph (Fin 2))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ u v : V, G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 1) → ¬ IsAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 0)).card → ¬ IsAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (f : Sym2 V → ℕ),
      Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) →
      ∑ v : V, (∑ e ∈ G.incidenceFinset v, f e) = G.edgeFinset.card * (G.edgeFinset.card + 1)) ∧
    (∀ n : ℕ, 3 ≤ n → IsAntimagic (SimpleGraph.pathGraph n)) ∧
    (∀ n : ℕ, 3 ≤ n → IsAntimagic (SimpleGraph.cycleGraph n)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (r : V),
      3 ≤ Fintype.card V → IsAntimagic (SimpleGraph.starGraph r)) ∧
    (∀ n : ℕ, 3 ≤ n → IsAntimagic (⊤ : SimpleGraph (Fin n)))) := by
  refine ⟨?_,?_,?_,?_,not_isAntimagic_K2,?_,?_,?_,path_antimagic,cycle_antimagic,?_,complete_antimagic⟩
  · intro V fV₁ fV₂ dV₁ dV₂ G dG₁ dG₂
    exact AntimagicResearch.isAntimagic_instances G fV₁ fV₂ dV₁ dV₂ dG₁ dG₂
  · intro V W _ _ _ _ G H _ _ h
    obtain ⟨i⟩ := h
    exact AntimagicResearch.isAntimagic_iso G H i
  · intro V _ _ G _ h
    exact ⟨AntimagicResearch.connected_card_split G h,AntimagicResearch.connected_card_ne_two_iff G h⟩
  · intro V _ _ G _ h
    exact AntimagicResearch.isAntimagic_card_le_one G h
  · intro V _ _ G _ h
    obtain ⟨u,v,hadj,hu,hv⟩ := h
    exact AntimagicResearch.not_isAntimagic_adj_degree_one G hadj hu hv
  · intro V _ _ G _ h
    have hl : 1 < (Finset.univ.filter (fun v : V => G.degree v = 0)).card := by omega
    obtain ⟨u,v,hu,hv,huv⟩ := Finset.one_lt_card_iff.mp hl
    exact AntimagicResearch.not_isAntimagic_two_isolated G huv
      ((G.degree_eq_zero u).mp (Finset.mem_filter.mp hu).2)
      ((G.degree_eq_zero v).mp (Finset.mem_filter.mp hv).2)
  · intro V _ _ G _ f h
    exact AntimagicResearch.antimagic_label_sum G f h
  · intro V _ _ r hn
    exact AntimagicResearch.star_antimagic r hn
