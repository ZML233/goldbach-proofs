import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

private theorem antiNoPair (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hg : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (∀ u v : V, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) ∧
    (Finset.univ.filter (fun v : V => G.degree v = 0)).card = 0 := by
  constructor
  · rintro u v huv ⟨hu,hv⟩
    have hu' := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
    have hv' := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
    have stay : ∀ {x y : V}, G.Walk x y → (x = u ∨ x = v) → (y = u ∨ y = v) := by
      intro x y w
      induction w with
      | nil => exact id
      | cons h _ ih =>
        rintro (rfl | rfl)
        · exact ih (.inr (hu'.unique h huv))
        · exact ih (.inl (hv'.unique h huv.symm))
    have hsub : (Finset.univ : Finset V) ⊆ {u,v} := by
      intro w _
      obtain ⟨p⟩ := hg u w
      simpa only [Finset.mem_insert,Finset.mem_singleton] using stay p (.inl rfl)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_pair huv.ne] at hle
    omega
  · haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (hg.preconnected.degree_pos_of_nontrivial v).ne' (Finset.mem_filter.mp hv).2

private theorem antiNtree (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hg : G.Connected) (ht : ¬ G.IsTree) : 3 ≤ Fintype.card V := by
  obtain ⟨v,p,hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp
    (show ¬ G.IsAcyclic from fun hh => ht ⟨hg,hh⟩)
  simpa only [Nat.card_eq_fintype_card] using hp.three_le_length.trans hp.length_le_natCard

theorem Conjectures.AntimagicGraphs.WaveTwoLosslessAssembly : (by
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
  let P_W1_A2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      2 ≤ d → G.IsRegularOfDegree d → IsAntimagic G
  let P_W1_A3 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ 1 →
      IsAntimagic G
  let P_W1_A4 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → Fintype.card V ≤ G.maxDegree + 3 →
      IsAntimagic G
  let P_B0 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → IsAntimagic G
  let P_B1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V → IsAntimagic G
  let P_B2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → IsAntimagic G
  let P_HigherNonTreeCore : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → 4 ≤ G.maxDegree →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      G.maxDegree + 3 < Fintype.card V →
      IsAntimagic G
  let P_W2_A1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.IsCompleteMultipartite → 3 ≤ Fintype.card V → IsAntimagic G
  let P_W2_A2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      (IsCaterpillar G ∨ IsSpider G ∨ IsEvenDegPath G) →
      IsAntimagic G
  let P_W2_A3 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → 15 ≤ G.minDegree → IsAntimagic G
  let P_W2_A4 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u v : V, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) →
      (Finset.univ.filter (fun v : V => G.degree v = 0)).card ≤ 1 →
      4182 * Fintype.card V ≤ 2 * G.edgeFinset.card →
      IsAntimagic G
  let P_W2_B1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 2)).card →
      ¬ IsCaterpillar G → ¬ IsSpider G → ¬ IsEvenDegPath G →
      IsAntimagic G
  let P_W2_B2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      ¬ G.IsCompleteMultipartite →
      4 ≤ G.maxDegree → G.maxDegree + 3 < Fintype.card V →
      2 * G.edgeFinset.card < 4182 * Fintype.card V →
      (G.IsBipartite → G.minDegree < 15) →
      IsAntimagic G
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V →
      (∀ u v : V, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) ∧
      (Finset.univ.filter (fun v : V => G.degree v = 0)).card = 0) ∧
    ((P_W1_A3 ∧ P_W2_A2 ∧ P_W2_B1) → P_B1) ∧
    ((P_W2_A1 ∧ P_W2_A3 ∧ P_W2_A4 ∧ P_W2_B2) → P_HigherNonTreeCore) ∧
    ((P_W1_A2 ∧ P_W1_A3 ∧ P_W1_A4 ∧ P_W2_A1 ∧ P_W2_A2 ∧ P_W2_A3 ∧ P_W2_A4 ∧
      P_W2_B1 ∧ P_B2 ∧ P_W2_B2) → P_B0) ∧
    (P_B0 → (P_B1 ∧ P_B2 ∧ P_W2_B1 ∧ P_W2_B2))) := by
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
  let P_W1_A2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      2 ≤ d → G.IsRegularOfDegree d → IsAntimagic G
  let P_W1_A3 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ 1 →
      IsAntimagic G
  let P_W1_A4 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → Fintype.card V ≤ G.maxDegree + 3 →
      IsAntimagic G
  let P_B0 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → IsAntimagic G
  let P_B1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V → IsAntimagic G
  let P_B2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → IsAntimagic G
  let P_HigherNonTreeCore : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → 4 ≤ G.maxDegree →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      G.maxDegree + 3 < Fintype.card V →
      IsAntimagic G
  let P_W2_A1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.IsCompleteMultipartite → 3 ≤ Fintype.card V → IsAntimagic G
  let P_W2_A2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      (IsCaterpillar G ∨ IsSpider G ∨ IsEvenDegPath G) →
      IsAntimagic G
  let P_W2_A3 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → 15 ≤ G.minDegree → IsAntimagic G
  let P_W2_A4 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u v : V, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) →
      (Finset.univ.filter (fun v : V => G.degree v = 0)).card ≤ 1 →
      4182 * Fintype.card V ≤ 2 * G.edgeFinset.card →
      IsAntimagic G
  let P_W2_B1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 2)).card →
      ¬ IsCaterpillar G → ¬ IsSpider G → ¬ IsEvenDegPath G →
      IsAntimagic G
  let P_W2_B2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      ¬ G.IsCompleteMultipartite →
      4 ≤ G.maxDegree → G.maxDegree + 3 < Fintype.card V →
      2 * G.edgeFinset.card < 4182 * Fintype.card V →
      (G.IsBipartite → G.minDegree < 15) →
      IsAntimagic G

  have tree : (P_W1_A3 ∧ P_W2_A2 ∧ P_W2_B1) → P_B1 := by
    rintro ⟨h₁,h₂,h₃⟩ V f d G dG ht hn
    by_cases hd : (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ 1
    · exact h₁ V G ht hn hd
    by_cases h : IsCaterpillar G ∨ IsSpider G ∨ IsEvenDegPath G
    · exact h₂ V G ht hn h
    exact h₃ V G ht hn (by omega) (fun hc => h (.inl hc))
      (fun hs => h (.inr (.inl hs))) (fun hp => h (.inr (.inr hp)))
  have core : (P_W2_A1 ∧ P_W2_A3 ∧ P_W2_A4 ∧ P_W2_B2) → P_HigherNonTreeCore := by
    rintro ⟨h₁,h₂,h₃,h₄⟩ V f d G dG hc ht hm hreg hn
    have hcard := antiNtree V G hc ht
    by_cases hpart : G.IsCompleteMultipartite
    · exact h₁ V G hc hpart hcard
    by_cases hedge : 4182 * Fintype.card V ≤ 2 * G.edgeFinset.card
    · obtain ⟨hpair,hzero⟩ := antiNoPair V G hc hcard
      exact h₃ V G hpair (hzero.le.trans (by decide)) hedge
    by_cases hb : G.IsBipartite ∧ 15 ≤ G.minDegree
    · exact h₂ V G hb.1 hb.2
    exact h₄ V G hc ht hreg hpart hm hn (lt_of_not_ge hedge)
      (fun hbi => lt_of_not_ge (fun hmin => hb ⟨hbi,hmin⟩))
  refine ⟨antiNoPair, tree, core, ?_, ?_⟩
  · rintro ⟨hra,hta,hma,hpa,hca,hba,hda,htb,hsub,hgen⟩ V f d G dG hc hn
    by_cases ht : G.IsTree
    · exact tree ⟨hta,hca,htb⟩ V G ht hn
    by_cases hm : G.maxDegree ≤ 3
    · exact hsub V G hc ht hm
    by_cases hclose : Fintype.card V ≤ G.maxDegree + 3
    · exact hma V G hc hn hclose
    by_cases hreg : ∃ d : ℕ, G.IsRegularOfDegree d
    · obtain ⟨k,hk⟩ := hreg
      haveI := hc.nonempty
      have hmax := hk.maxDegree_eq
      exact hra V G k (by omega) hk
    exact core ⟨hpa,hba,hda,hgen⟩ V G hc ht (by omega) hreg (lt_of_not_ge hclose)
  · intro hall
    exact ⟨fun V _ _ G _ ht hn => hall V G ht.connected hn,
      fun V _ _ G _ hc ht _ => hall V G hc (antiNtree V G hc ht),
      fun V _ _ G _ ht hn _ _ _ _ => hall V G ht.connected hn,
      fun V _ _ G _ hc ht _ _ _ _ _ _ => hall V G hc (antiNtree V G hc ht)⟩
