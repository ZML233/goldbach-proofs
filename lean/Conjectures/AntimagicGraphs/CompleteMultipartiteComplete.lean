import Mathlib
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies
import Conjectures.AntimagicGraphs.HighMaxDegreeYilma
import Conjectures.AntimagicGraphs.CompleteMultipartiteComplete.IsomorphismReduction
import Conjectures.AntimagicGraphs.CompleteMultipartiteComplete.SerpentineCore

theorem Conjectures.AntimagicGraphs.CompleteMultipartiteComplete : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.IsCompleteMultipartite → 3 ≤ Fintype.card V → IsAntimagic G) := by
  dsimp only
  intro V instF instE G instD hconn hcm hcard
  classical
  obtain ⟨r, n, hr, hmono, hn1, ⟨e⟩⟩ :=
    Conjectures.AntimagicGraphs.CompleteMultipartiteCompleteHelpers.completeMultipartite_iso_canonical
      V G hconn hcm hcard
  let G' := SimpleGraph.completeMultipartiteGraph (fun i : Fin r => Fin (n i))
  have hcard' : 3 ≤ Fintype.card (Σ i : Fin r, Fin (n i)) := by
    rw [← Fintype.card_congr e.toEquiv]
    exact hcard
  have hconn' : G'.Connected := by
    have hne : Nonempty (Σ i : Fin r, Fin (n i)) :=
      ⟨⟨⟨0, by omega⟩, ⟨0, hn1 ⟨0, by omega⟩⟩⟩⟩
    refine @SimpleGraph.Connected.mk _ G' (fun u v => ?_) hne
    by_cases huv : u.1 = v.1
    · by_cases h0 : u.1.val = 0
      · let w : Σ i : Fin r, Fin (n i) := ⟨⟨1, by omega⟩, ⟨0, hn1 ⟨1, by omega⟩⟩⟩
        have huw : G'.Adj u w := by
          simp only [G', SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
            SimpleGraph.top_adj, ne_eq]
          intro h
          have hv := congrArg Fin.val h
          change u.1.val = 1 at hv
          omega
        have hwv : G'.Adj w v := by
          simp only [G', SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
            SimpleGraph.top_adj, ne_eq]
          intro h
          have hv := congrArg Fin.val h
          have huvv : u.1.val = v.1.val := congrArg Fin.val huv
          change 1 = v.1.val at hv
          omega
        exact (SimpleGraph.Adj.reachable huw).trans (SimpleGraph.Adj.reachable hwv)
      · let w : Σ i : Fin r, Fin (n i) := ⟨⟨0, by omega⟩, ⟨0, hn1 ⟨0, by omega⟩⟩⟩
        have huw : G'.Adj u w := by
          simp only [G', SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
            SimpleGraph.top_adj, ne_eq]
          intro h
          have hv := congrArg Fin.val h
          change u.1.val = 0 at hv
          omega
        have hwv : G'.Adj w v := by
          simp only [G', SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
            SimpleGraph.top_adj, ne_eq]
          intro h
          have hv := congrArg Fin.val h
          have huvv : u.1.val = v.1.val := congrArg Fin.val huv
          change 0 = v.1.val at hv
          omega
        exact (SimpleGraph.Adj.reachable huw).trans (SimpleGraph.Adj.reachable hwv)
    · exact SimpleGraph.Adj.reachable (by
        simp only [G', SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
          SimpleGraph.top_adj, ne_eq]
        exact huv)
  have h_iso := (AntimagicResearch.isAntimagic_iso G G' e).mpr
  by_cases hsmall : n ⟨0, by omega⟩ ≤ 3
  · let v0 : Σ i : Fin r, Fin (n i) := ⟨⟨0, by omega⟩, ⟨0, hn1 ⟨0, by omega⟩⟩⟩
    have hpart0 : (Finset.univ.filter (fun w : Σ i : Fin r, Fin (n i) => w.1 = v0.1)).card ≤ 3 := by
      have hinj : Set.InjOn
          (fun w : Σ i : Fin r, Fin (n i) =>
            if h : w.1 = v0.1 then Fin.cast (congrArg n h) w.2 else ⟨0, hn1 v0.1⟩)
          (Finset.univ.filter (fun w : Σ i : Fin r, Fin (n i) => w.1 = v0.1)) := by
        intro w1 hw1 w2 hw2 heq
        rcases w1 with ⟨p1, a1⟩
        rcases w2 with ⟨p2, a2⟩
        have h1 : p1 = v0.1 := (Finset.mem_filter.mp hw1).2
        have h2 : p2 = v0.1 := (Finset.mem_filter.mp hw2).2
        dsimp only at heq
        rw [dif_pos h1, dif_pos h2] at heq
        subst h1
        subst h2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val heq)))
      have hsub := Finset.card_le_card_of_injOn
        (fun w : Σ i : Fin r, Fin (n i) =>
          if h : w.1 = v0.1 then Fin.cast (congrArg n h) w.2 else ⟨0, hn1 v0.1⟩)
        (fun _ _ => Finset.mem_univ _) hinj
      rw [Finset.card_univ, Fintype.card_fin] at hsub
      exact hsub.trans hsmall
    have hopp : (Finset.univ.filter (fun w : Σ i : Fin r, Fin (n i) => ¬ w.1 = v0.1)).card ≤
        G'.maxDegree := by
      have hsub : Finset.univ.filter (fun w : Σ i : Fin r, Fin (n i) => ¬ w.1 = v0.1) ⊆
          G'.neighborFinset v0 := by
        intro w hw
        rw [G'.mem_neighborFinset]
        simp only [G', SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj,
          SimpleGraph.top_adj, ne_eq]
        exact Ne.symm (Finset.mem_filter.mp hw).2
      exact (Finset.card_le_card hsub).trans (by
        rw [G'.card_neighborFinset_eq_degree]
        exact G'.degree_le_maxDegree v0)
    have hmax : Fintype.card (Σ i : Fin r, Fin (n i)) ≤ G'.maxDegree + 3 := by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Σ i : Fin r, Fin (n i))))
        (p := fun w => w.1 = v0.1)
      rw [Finset.card_univ] at hsplit
      omega
    have hy := Conjectures.AntimagicGraphs.HighMaxDegreeYilma
      (Σ i : Fin r, Fin (n i)) G' hconn' hcard' hmax
    have hy' : AntimagicResearch.IsAntimagic G' := by
      simpa [AntimagicResearch.IsAntimagic] using hy
    exact (AntimagicResearch.isAntimagic_instances G instF _ instE _ instD _).mpr (h_iso hy')
  · have hn4 : ∀ i : Fin r, 4 ≤ n i := by
      intro i
      have hi0 : (⟨0, by omega⟩ : Fin r) ≤ i := Fin.mk_le_mk.mpr (Nat.zero_le _)
      have := hmono hi0
      omega
    have hlg :=
      Conjectures.AntimagicGraphs.CompleteMultipartiteCompleteHelpers.canonical_large_parts_antimagic
        r n hr hmono hn4
    exact (AntimagicResearch.isAntimagic_instances G instF _ instE _ instD _).mpr (h_iso hlg)
