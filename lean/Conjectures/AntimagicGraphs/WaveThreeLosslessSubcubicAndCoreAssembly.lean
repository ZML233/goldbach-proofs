import Mathlib
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies
import Conjectures.AntimagicGraphs.RegularGraphsComplete
import Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo
import Conjectures.AntimagicGraphs.HighMaxDegreeYilma
import Conjectures.AntimagicGraphs.LosslessAssembly
import Conjectures.AntimagicGraphs.CompleteMultipartiteComplete
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees
import Conjectures.AntimagicGraphs.BipartiteMinDegreeFifteen
import Conjectures.AntimagicGraphs.EcclesLargeAverageDegree
import Conjectures.AntimagicGraphs.WaveTwoLosslessAssembly

set_option maxHeartbeats 1800000 in
theorem Conjectures.AntimagicGraphs.WaveThreeLosslessSubcubicAndCoreAssembly : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsOrientation : ∀ {V : Type} (G : SimpleGraph V) (R : V → V → Prop), Prop :=
    fun G R =>
      (∀ u v, G.Adj u v ↔ R u v ∨ R v u) ∧ (∀ u v, ¬ (R u v ∧ R v u))
  let subdivGraph : ∀ {V : Type} (R : V → V → Prop) (k : ℕ),
      SimpleGraph (V ⊕ ({ p : V × V // R p.1 p.2 } × Fin (k + 1))) :=
    fun {V} R k =>
      SimpleGraph.fromRel fun a b =>
        match a, b with
        | Sum.inl u, Sum.inr (p, i) => p.1.1 = u ∧ i.1 = 0 ∨ p.1.2 = u ∧ i.1 = k
        | Sum.inr (p, i), Sum.inr (q, j) => p = q ∧ i.1 + 1 = j.1
        | _, _ => False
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
  let IsCartesianComposite : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (m₁ m₂ : ℕ) (H₁ : SimpleGraph (Fin m₁)) (H₂ : SimpleGraph (Fin m₂)),
        2 ≤ m₁ ∧ 2 ≤ m₂ ∧ Nonempty (G ≃g H₁.boxProd H₂)
  let IsUniformCubicSubdivGe3 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (k : ℕ),
        H.IsRegularOfDegree 3 ∧ 2 ≤ k ∧
        Nonempty (G ≃g subdivGraph (fun u v : Fin m => H.Adj u v ∧ u < v) k)
  let IsUniformSubdivLowDeg2Tree : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj) (k : ℕ),
        T.IsTree ∧ 3 ≤ m ∧
        (Finset.univ.filter (fun v : Fin m => T.degree v = 2)).card ≤ 1 ∧
        Nonempty (G ≃g subdivGraph (fun u v : Fin m => T.Adj u v ∧ u < v) k)
  let P_B0 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → IsAntimagic G
  let P_B2 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → IsAntimagic G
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
  let P_W3_A1 : Prop :=
    (∀ (W V : Type) [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
        (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]
        [DecidableRel (H.boxProd G).Adj] (k : ℕ),
      H.Connected → 2 ≤ Fintype.card W → 2 ≤ k → G.IsRegularOfDegree k →
      IsAntimagic (H.boxProd G)) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        [DecidableRel (H.boxProd (⊤ : SimpleGraph (Fin 2))).Adj],
      H.Connected → 2 ≤ Fintype.card W →
      ((∃ w : W, Odd (H.degree w)) ∨ 2 * Fintype.card W ≤ H.edgeFinset.card + 2) →
      IsAntimagic (H.boxProd (⊤ : SimpleGraph (Fin 2))))
  let P_W3_A2 : Prop :=
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : V → V → Prop) [DecidableRel R] (d k : ℕ)
        [DecidableRel (subdivGraph R k).Adj],
      IsOrientation G R →
      ((3 ≤ d ∧ 2 ≤ k) ∨ (4 ≤ d ∧ 1 ≤ k)) →
      G.IsRegularOfDegree d →
      IsAntimagic (subdivGraph R k)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (R : V → V → Prop) [DecidableRel R] (k : ℕ)
        [DecidableRel (subdivGraph R k).Adj],
      IsOrientation G R →
      IsAntimagic G → 3 ≤ G.minDegree → 2 ≤ k → 2 * G.maxDegree ≤ k + 2 →
      IsAntimagic (subdivGraph R k))
  let P_W3_A3 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (R : V → V → Prop) [DecidableRel R] (k : ℕ)
      [DecidableRel (subdivGraph R k).Adj],
      IsOrientation G R →
      G.IsTree → 3 ≤ Fintype.card V →
      (Finset.univ.filter (fun v : V => G.degree v = 2)).card ≤ 1 →
      IsAntimagic (subdivGraph R k)
  let P_W3_B1 : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      G.maxDegree + 3 < Fintype.card V →
      ¬ IsCartesianComposite G →
      ¬ IsUniformCubicSubdivGe3 G →
      IsAntimagic G
  let P_W3_TreeResidual : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 3 ≤ Fintype.card V →
      2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 2)).card →
      ¬ IsCaterpillar G → ¬ IsSpider G → ¬ IsEvenDegPath G →
      ¬ IsUniformSubdivLowDeg2Tree G →
      IsAntimagic G
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.maxDegree ≤ 3 → (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
      IsCartesianComposite G → P_W3_A1 → IsAntimagic G) ∧
    ((P_W3_A1 ∧ P_W3_A2 ∧ P_W3_B1) → P_B2) ∧
    ((P_W3_A3 ∧ P_W3_TreeResidual) → P_W2_B1) ∧
    ((P_W3_A1 ∧ P_W3_A2 ∧ P_W3_A3 ∧ P_W3_B1 ∧ P_W3_TreeResidual ∧ P_W2_B2) → P_B0) ∧
    ((P_B2 → P_W3_B1) ∧ (P_B0 → P_W3_B1))) := by
  classical
  intro IsAntimagic IsOrientation subdivGraph IsCaterpillar IsSpider IsEvenDegPath
    IsCartesianComposite IsUniformCubicSubdivGe3 IsUniformSubdivLowDeg2Tree
    P_B0 P_B2 P_W2_B1 P_W2_B2 P_W3_A1 P_W3_A2 P_W3_A3 P_W3_B1 P_W3_TreeResidual
  have transport := Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.2.1
  have waveOne := Conjectures.AntimagicGraphs.LosslessAssembly
  have waveTwo := Conjectures.AntimagicGraphs.WaveTwoLosslessAssembly
  have products : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → G.maxDegree ≤ 3 →
      (¬ ∃ d : ℕ, G.IsRegularOfDegree d) → IsCartesianComposite G → P_W3_A1 →
      IsAntimagic G := by
    intro V _ _ G _ hc hm hir hprod hA
    -- The degree bound rules out a pair of vertices of degree at least two.
    obtain ⟨m, n, H, K, hm', hn', ⟨e⟩⟩ := hprod
    have hc' := e.connected_iff.mp hc
    have cH := hc'.ofBoxProdLeft
    have cK := hc'.ofBoxProdRight
    have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; omega)
    have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_fin]; omega)
    have bound (x : Fin m) (y : Fin n) : H.degree x + K.degree y ≤ 3 := by
      have h := (G.degree_le_maxDegree (e.symm (x,y))).trans hm
      rw [e.symm.degree_eq, SimpleGraph.degree_boxProd] at h
      exact h
    have small : H.IsRegularOfDegree 1 ∨ K.IsRegularOfDegree 1 := by
      by_cases h : H.IsRegularOfDegree 1
      · exact .inl h
      right
      obtain ⟨x, hx⟩ := not_forall.mp h
      intro y
      have hx' := cH.preconnected.degree_pos_of_nontrivial x
      have hy' := cK.preconnected.degree_pos_of_nontrivial y
      have := bound x y
      omega
    -- Put the regular factor second, and identify it with the two-point graph.
    have prism : ∀ (a b : ℕ) (A : SimpleGraph (Fin a)) (B : SimpleGraph (Fin b))
        [DecidableRel A.Adj] [DecidableRel B.Adj],
        2 ≤ a → 2 ≤ b → (G ≃g A.boxProd B) → B.IsRegularOfDegree 1 →
        IsAntimagic G := by
      intro a b A B _ _ ha hb f hB
      have cc := f.connected_iff.mp hc
      have cA := cc.ofBoxProdLeft
      have cB := cc.ofBoxProdRight
      have hb2 : Fintype.card (Fin b) = 2 := by
        by_contra hne
        have h3 : 3 ≤ Fintype.card (Fin b) := by
          rw [Fintype.card_fin] at hne ⊢
          omega
        have := waveOne.2.1 _ B 1 cB h3 hB
        omega
      have hiso : Nonempty (B ≃g (⊤ : SimpleGraph (Fin 2))) := by
        by_contra hno
        exact ((Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.2.2.1 _ B cB).2.mpr hno) hb2
      obtain ⟨j⟩ := hiso
      let k : A.boxProd B ≃g A.boxProd (⊤ : SimpleGraph (Fin 2)) :=
        ⟨Equiv.prodCongr (Equiv.refl _) j.toEquiv, by
          intro x y
          change (A.Adj x.1 y.1 ∧ j x.2 = j y.2 ∨
              (⊤ : SimpleGraph (Fin 2)).Adj (j x.2) (j y.2) ∧ x.1 = y.1) ↔
            (A.Adj x.1 y.1 ∧ x.2 = y.2 ∨ B.Adj x.2 y.2 ∧ x.1 = y.1)
          rw [j.injective.eq_iff, j.map_adj_iff]⟩
      have odd : ∃ x, Odd (A.degree x) := by
        by_contra hno
        have : Nontrivial (Fin a) := Fintype.one_lt_card_iff_nontrivial.mp
          (by rw [Fintype.card_fin]; omega)
        apply hir
        refine ⟨3, ?_⟩
        intro v
        have hp := cA.preconnected.degree_pos_of_nontrivial (f v).1
        have hn : A.degree (f v).1 ≠ 1 := fun h => hno ⟨(f v).1, ⟨0, h⟩⟩
        have hle := (G.degree_le_maxDegree v).trans hm
        rw [← f.degree_eq v, SimpleGraph.degree_boxProd, hB] at hle ⊢
        omega
      apply (transport _ _ G _ ⟨f.trans k⟩).mpr
      exact hA.2 _ A cA (by rw [Fintype.card_fin]; exact ha) (.inl odd)
    rcases small with h | h
    · exact prism n m K H hn' hm' (e.trans (H.boxProdComm K)) h
    · exact prism m n H K hm' hn' e h
  have orient : ∀ (m : ℕ) (T : SimpleGraph (Fin m)),
      IsOrientation T (fun u v => T.Adj u v ∧ u < v) := by
    intro m T
    constructor
    · intro u v
      constructor
      · intro h
        rcases lt_or_gt_of_ne h.ne with hl | hr
        · exact .inl ⟨h, hl⟩
        · exact .inr ⟨h.symm, hr⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact h
        · exact h.symm
    · rintro u v ⟨⟨_, h⟩, ⟨_, h'⟩⟩
      exact (lt_asymm h h')
  have subcubic : (P_W3_A1 ∧ P_W3_A2 ∧ P_W3_B1) → P_B2 := by
    rintro ⟨a1, a2, core⟩
    refine waveOne.2.2.2.1 ⟨Conjectures.AntimagicGraphs.RegularGraphsComplete, Conjectures.AntimagicGraphs.HighMaxDegreeYilma, ?_⟩
    intro V _ _ G _ hc ht hd hr hs
    by_cases hp : IsCartesianComposite G
    · exact products V G hc hd hr hp a1
    by_cases hu : IsUniformCubicSubdivGe3 G
    · obtain ⟨m, H, inst, k, hreg, hk, e⟩ := hu
      apply (transport _ _ G _ e).mpr
      exact a2.1 _ H _ 3 k (orient m H) (.inl ⟨le_rfl, hk⟩) hreg
    exact core V G hc ht hd hr hs hp hu
  have trees : (P_W3_A3 ∧ P_W3_TreeResidual) → P_W2_B1 := by
    rintro ⟨a3, core⟩ V _ _ G _ ht hv hd hc hs he
    by_cases hu : IsUniformSubdivLowDeg2Tree G
    · obtain ⟨m, T, inst, k, htree, hm, htwo, e⟩ := hu
      apply (transport _ _ G _ e).mpr
      exact a3 _ T _ k (orient m T) htree (by rw [Fintype.card_fin]; exact hm) htwo
    exact core V G ht hv hd hc hs he hu
  refine ⟨products, subcubic, trees, ?_, ?_, ?_⟩
  · rintro ⟨a1, a2, a3, b1, tr, b2⟩
    exact waveTwo.2.2.2.1
      ⟨Conjectures.AntimagicGraphs.RegularGraphsComplete, Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo, Conjectures.AntimagicGraphs.HighMaxDegreeYilma,
        Conjectures.AntimagicGraphs.CompleteMultipartiteComplete, Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees,
        Conjectures.AntimagicGraphs.BipartiteMinDegreeFifteen, Conjectures.AntimagicGraphs.EcclesLargeAverageDegree,
        trees ⟨a3, tr⟩, subcubic ⟨a1, a2, b1⟩, b2⟩
  · intro h V _ _ G _ hc ht hd _ _ _ _
    exact h V G hc ht hd
  · intro h V _ _ G _ hc ht _ _ _ _ _
    exact h V G hc (waveOne.1 V G hc ht)
