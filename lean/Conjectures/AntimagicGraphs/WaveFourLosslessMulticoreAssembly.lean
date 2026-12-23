import Mathlib
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies
import Conjectures.AntimagicGraphs.RegularGraphsComplete
import Conjectures.AntimagicGraphs.HighMaxDegreeYilma
import Conjectures.AntimagicGraphs.LosslessAssembly
import Conjectures.AntimagicGraphs.CompleteMultipartiteComplete
import Conjectures.AntimagicGraphs.BipartiteMinDegreeFifteen
import Conjectures.AntimagicGraphs.EcclesLargeAverageDegree
import Conjectures.AntimagicGraphs.WaveTwoLosslessAssembly
import Conjectures.AntimagicGraphs.CartesianProductsAndPrisms
import Conjectures.AntimagicGraphs.UniformSubdivisionsRegularAndHighMinDeg
import Conjectures.AntimagicGraphs.UniformSubdividedLowDegTwoTrees
import Conjectures.AntimagicGraphs.WaveThreeLosslessSubcubicAndCoreAssembly

set_option maxHeartbeats 2500000 in
theorem Conjectures.AntimagicGraphs.WaveFourLosslessMulticoreAssembly : (by
  let GP : Type 1 := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop
  let AllG (Q : GP) : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Q G
  let AM : GP := fun {V} _ _ G _ =>
    ∃ f : (Sym2 V → ℕ),
      Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let subdivGraph : ∀ {V : Type} (R : V → V → Prop) (k : ℕ),
      SimpleGraph (V ⊕ ({ p : V × V // R p.1 p.2 } × Fin (k + 1))) :=
    fun {V} R k =>
      SimpleGraph.fromRel fun a b =>
        match a, b with
        | Sum.inl u, Sum.inr (p, i) => p.1.1 = u ∧ i.1 = 0 ∨ p.1.2 = u ∧ i.1 = k
        | Sum.inr (p, i), Sum.inr (q, j) => p = q ∧ i.1 + 1 = j.1
        | _, _ => False
  let cycleSpiderGraph : ∀ (r t : ℕ) (b : Fin t → ℕ),
      SimpleGraph (Fin r ⊕ (Σ i : Fin t, Fin (b i))) :=
    fun r t b =>
      SimpleGraph.fromRel fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => (u.1 + 1) % r = v.1
        | Sum.inl u, Sum.inr ⟨_, s⟩ => u.1 = 0 ∧ s.1 = 0
        | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
        | _, _ => False
  let thetaGraph : ∀ (k : ℕ) (a : Fin k → ℕ),
      SimpleGraph (Bool ⊕ (Σ i : Fin k, Fin (a i - 1))) :=
    fun k a =>
      SimpleGraph.fromRel fun x y =>
        match x, y with
        | Sum.inl false, Sum.inl true => ∃ i : Fin k, a i = 1
        | Sum.inl false, Sum.inr ⟨_, s⟩ => s.1 = 0
        | Sum.inl true, Sum.inr ⟨i, s⟩ => s.1 + 2 = a i
        | Sum.inr ⟨i, s⟩, Sum.inr ⟨j, s'⟩ => i = j ∧ s.1 + 1 = s'.1
        | _, _ => False
  let lexProd : ∀ {U W : Type}, SimpleGraph U → SimpleGraph W → SimpleGraph (U × W) :=
    fun G H =>
      SimpleGraph.fromRel fun a b => G.Adj a.1 b.1 ∨ (a.1 = b.1 ∧ H.Adj a.2 b.2)
  let Cat : GP := fun {V} _ _ G _ =>
    ∀ v : V, 2 ≤ G.degree v → (Finset.univ.filter (fun u : V => G.Adj v u ∧ 2 ≤ G.degree u)).card ≤ 2
  let Spi : GP := fun {V} _ _ G _ =>
    (Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤ 1
  let EvP : GP := fun {V} _ _ G _ =>
    (∀ v : V, G.degree v % 2 = 0 →
      (Finset.univ.filter (fun u : V => G.Adj v u ∧ G.degree u % 2 = 0)).card ≤ 2) ∧
    2 * (Finset.univ.filter (fun v : V => G.degree v % 2 = 0)).card ≤
      (∑ v ∈ Finset.univ.filter (fun v : V => G.degree v % 2 = 0),
        (Finset.univ.filter (fun u : V => G.Adj v u ∧ G.degree u % 2 = 0)).card) + 2
  let CartC : GP := fun {V} _ _ G _ =>
    ∃ (m₁ m₂ : ℕ) (H₁ : SimpleGraph (Fin m₁)) (H₂ : SimpleGraph (Fin m₂)),
      2 ≤ m₁ ∧ 2 ≤ m₂ ∧ Nonempty (G ≃g H₁.boxProd H₂)
  let UCub : GP := fun {V} _ _ G _ =>
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (k : ℕ),
      H.IsRegularOfDegree 3 ∧ 2 ≤ k ∧
      Nonempty (G ≃g subdivGraph (fun u v : Fin m => H.Adj u v ∧ u < v) k)
  let UTree : GP := fun {V} _ _ G _ =>
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj) (k : ℕ),
      T.IsTree ∧ 3 ≤ m ∧ (Finset.univ.filter (fun v : Fin m => T.degree v = 2)).card ≤ 1 ∧
      Nonempty (G ≃g subdivGraph (fun u v : Fin m => T.Adj u v ∧ u < v) k)
  let LeafD : GP := fun {V} _ _ G _ =>
    G.Connected ∧ 3 ≤ Fintype.card V ∧
    ∀ v : V, 2 ≤ G.degree v → ∃ u : V, G.Adj v u ∧ G.degree u = 1
  let CycS : GP := fun {V} _ _ G _ =>
    ∃ (r t : ℕ) (b : Fin t → ℕ),
      3 ≤ r ∧ 1 ≤ t ∧ (∀ i : Fin t, 1 ≤ b i) ∧ Nonempty (G ≃g cycleSpiderGraph r t b)
  let GenT : GP := fun {V} _ _ G _ =>
    ∃ (k : ℕ) (a : Fin k → ℕ),
      3 ≤ k ∧ (∀ i : Fin k, 1 ≤ a i) ∧
      (Finset.univ.filter (fun i : Fin k => a i = 1)).card ≤ 1 ∧
      Nonempty (G ≃g thetaGraph k a)
  let RegProd (op : ∀ {U W : Type}, SimpleGraph U → SimpleGraph W → SimpleGraph (U × W)) : GP :=
    fun {V} _ _ G _ =>
      ∃ (m₁ m₂ : ℕ) (H₁ : SimpleGraph (Fin m₁)) (H₂ : SimpleGraph (Fin m₂)) (_ : DecidableRel H₂.Adj) (k : ℕ),
        2 ≤ m₁ ∧ 3 ≤ m₂ ∧ 2 ≤ k ∧ H₂.IsRegularOfDegree k ∧ Nonempty (G ≃g op H₁ H₂)
  let UReg : GP := fun {V} _ _ G _ =>
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (d k : ℕ),
      4 ≤ d ∧ 1 ≤ k ∧ H.IsRegularOfDegree d ∧
      Nonempty (G ≃g subdivGraph (fun u v : Fin m => H.Adj u v ∧ u < v) k)
  let UMin : GP := fun {V} _ _ G _ =>
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (k : ℕ),
      4 ≤ m ∧ 3 ≤ H.minDegree ∧ 2 ≤ k ∧ 2 * H.maxDegree ≤ k + 2 ∧
      Nonempty (G ≃g subdivGraph (fun u v : Fin m => H.Adj u v ∧ u < v) k)
  let Sub3 (Q : GP) : Prop := AllG (fun {V} _ _ G _ =>
    G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → (¬ ∃ d : ℕ, G.IsRegularOfDegree d) →
    G.maxDegree + 3 < Fintype.card V → ¬ CartC G → ¬ UCub G → Q G)
  let Mid (Q : GP) : Prop := AllG (fun {V} _ _ G _ =>
    G.Connected → ¬ G.IsTree → (¬ ∃ d : ℕ, G.IsRegularOfDegree d) → ¬ G.IsCompleteMultipartite →
    4 ≤ G.maxDegree → G.maxDegree + 3 < Fintype.card V →
    2 * G.edgeFinset.card < 4182 * Fintype.card V → (G.IsBipartite → G.minDegree < 15) → Q G)
  let TrC (Q : GP) : Prop := AllG (fun {V} _ _ G _ =>
    G.IsTree → 3 ≤ Fintype.card V → 2 ≤ (Finset.univ.filter (fun v : V => G.degree v = 2)).card →
    ¬ Cat G → ¬ Spi G → ¬ EvP G → Q G)
  let P_B0 : Prop := AllG (fun {V} _ _ G _ => G.Connected → 3 ≤ Fintype.card V → AM G)
  let P_B2 : Prop := AllG (fun {_} _ _ G _ => G.Connected → ¬ G.IsTree → G.maxDegree ≤ 3 → AM G)
  let P_W2_B1 : Prop := TrC (fun G => AM G)
  let P_W2_B2 : Prop := Mid (fun G => AM G)
  let P_W3_B1 : Prop := Sub3 (fun G => AM G)
  let P_W3_Tr : Prop := TrC (fun G => ¬ UTree G → AM G)
  let P_W4_A1 : Prop := AllG (fun G => LeafD G → AM G) ∧ AllG (fun G => CycS G → AM G)
  let P_W4_A2 : Prop := AllG (fun G => GenT G → AM G)
  let P_W4_A3 : Prop :=
    ∀ (U W : Type) [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
      (G : SimpleGraph U) (H : SimpleGraph W)
      [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (lexProd G H).Adj] (k : ℕ),
      2 ≤ Fintype.card U → 3 ≤ Fintype.card W → 2 ≤ k → H.IsRegularOfDegree k →
      AM (lexProd G H)
  let P_W4_B1 : Prop := Sub3 (fun G => ¬ LeafD G → ¬ CycS G → ¬ GenT G → AM G)
  let P_W4_B2 : Prop := Mid (fun G =>
    ¬ RegProd SimpleGraph.boxProd G → ¬ UReg G → ¬ UMin G →
    ¬ LeafD G → ¬ CycS G → ¬ GenT G → ¬ RegProd lexProd G → AM G)
  let P_W4_Tr : Prop := TrC (fun G => ¬ UTree G → ¬ LeafD G → AM G)
  exact
    ((P_W4_A1 ∧ P_W4_A2 ∧ P_W4_B1) → (P_W3_B1 ∧ P_B2)) ∧
    ((P_W4_A1 ∧ P_W4_A2 ∧ P_W4_A3 ∧ P_W4_B2) → P_W2_B2) ∧
    ((P_W4_A1 ∧ P_W4_Tr) → (P_W3_Tr ∧ P_W2_B1)) ∧
    ((P_W4_A1 ∧ P_W4_A2 ∧ P_W4_A3 ∧ P_W4_B1 ∧ P_W4_B2 ∧ P_W4_Tr) → P_B0) ∧
    (((P_W3_B1 → P_W4_B1) ∧ (P_B2 → P_W4_B1) ∧ (P_B0 → P_W4_B1)) ∧
     ((P_W2_B2 → P_W4_B2) ∧ (P_B0 → P_W4_B2)))) := by
  have base := Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies
  have reg := Conjectures.AntimagicGraphs.RegularGraphsComplete
  have high := Conjectures.AntimagicGraphs.HighMaxDegreeYilma
  have wave1 := Conjectures.AntimagicGraphs.LosslessAssembly
  have multi := Conjectures.AntimagicGraphs.CompleteMultipartiteComplete
  have bip := Conjectures.AntimagicGraphs.BipartiteMinDegreeFifteen
  have eccl := Conjectures.AntimagicGraphs.EcclesLargeAverageDegree
  have wave2 := Conjectures.AntimagicGraphs.WaveTwoLosslessAssembly
  have box := Conjectures.AntimagicGraphs.CartesianProductsAndPrisms
  have subdiv := Conjectures.AntimagicGraphs.UniformSubdivisionsRegularAndHighMinDeg
  have tree := Conjectures.AntimagicGraphs.UniformSubdividedLowDegTwoTrees
  have wave3 := Conjectures.AntimagicGraphs.WaveThreeLosslessSubcubicAndCoreAssembly
  classical
  intro GP AllG AM subdivGraph cycleSpiderGraph thetaGraph lexProd Cat Spi EvP CartC UCub UTree
    LeafD CycS GenT RegProd UReg UMin Sub3 Mid TrC B0 B2 W2Tree W2Mid W3Sub W3Tree
    A1 A2 A3 B1' B2' Tr'
  have transfer := base.2.1
  have orient (m : ℕ) (H : SimpleGraph (Fin m)) :
      (∀ u v, H.Adj u v ↔ (H.Adj u v ∧ u < v) ∨ (H.Adj v u ∧ v < u)) ∧
      ∀ u v, ¬ ((H.Adj u v ∧ u < v) ∧ (H.Adj v u ∧ v < u)) := by
    constructor
    · intro u v
      constructor
      · intro a
        rcases lt_or_gt_of_ne a.ne with h | h
        · exact .inl ⟨a,h⟩
        · exact .inr ⟨a.symm,h⟩
      · rintro (⟨a,_⟩|⟨a,_⟩)
        · exact a
        · exact a.symm
    · exact fun _ _ h => lt_asymm h.1.2 h.2.2

  -- Project each internal vertex to the first endpoint of its oriented edge.
  -- A subdivided walk projects to a chain of equal or adjacent base vertices.
  have collapse (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (k : ℕ)
      (hm : 4 ≤ m) (hd : 3 ≤ H.minDegree)
      (hc : (subdivGraph (fun u v => H.Adj u v ∧ u < v) k).Connected) :
      H.Connected ∧ ¬ H.IsTree ∧
      Fintype.card (Fin m) < Fintype.card
        (Fin m ⊕ ({e : Fin m × Fin m // H.Adj e.1 e.2 ∧ e.1 < e.2} × Fin (k+1))) := by
    let E := {e : Fin m × Fin m // H.Adj e.1 e.2 ∧ e.1 < e.2}
    let D := Fin m ⊕ (E × Fin (k+1))
    let F : SimpleGraph D := subdivGraph (fun u v => H.Adj u v ∧ u < v) k
    let π : D → Fin m := Sum.elim id (fun x => x.1.val.1)
    have step (x y : D) (h : F.Adj x y) : H.Reachable (π x) (π y) := by
      have q := (SimpleGraph.fromRel_adj _ x y).mp h
      rcases x with u | ⟨e,i⟩ <;> rcases y with v | ⟨f,j⟩
      · exact False.elim (q.2.elim id id)
      · change H.Reachable u f.val.1
        rcases q.2 with (⟨a,_⟩|⟨a,_⟩)|bad
        · rw [← a]
        · rw [← a]
          exact f.property.1.symm.reachable
        · exact False.elim bad
      · change H.Reachable e.val.1 v
        rcases q.2 with bad|(⟨a,_⟩|⟨a,_⟩)
        · exact False.elim bad
        · rw [← a]
        · rw [← a]
          exact e.property.1.reachable
      · change H.Reachable e.val.1 f.val.1
        have he : e=f := q.2.elim (fun z => z.1) (fun z => z.1.symm)
        rw [he]
    have chain {x y : D} (w : F.Walk x y) : H.Reachable (π x) (π y) := by
      induction w with
      | nil => exact .rfl
      | cons h _ ih => exact (step _ _ h).trans ih
    let u : Fin m := ⟨0,by omega⟩
    refine ⟨@SimpleGraph.Connected.mk _ H ?_ ⟨u⟩,?_,?_⟩
    · intro v w
      obtain ⟨path⟩ := hc.preconnected (.inl v) (.inl w)
      exact chain path
    · intro h
      have a := h.card_edgeFinset
      have b : (∑ _v : Fin m, (3:ℕ)) ≤ ∑ v, H.degree v :=
        Finset.sum_le_sum (fun v _ => hd.trans (H.minDegree_le_degree v))
      rw [H.sum_degrees_eq_twice_card_edges,Finset.sum_const,Finset.card_univ,smul_eq_mul] at b
      omega
    · obtain ⟨v,a⟩ := (H.degree_pos_iff_exists_adj u).mp
        (lt_of_lt_of_le (by decide : 0 < 3) (hd.trans (H.minDegree_le_degree u)))
      have ne : Nonempty E := by
        rcases lt_or_gt_of_ne a.ne with z|z
        · exact ⟨⟨(u,v),a,z⟩⟩
        · exact ⟨⟨(v,u),a.symm,z⟩⟩
      have pos : 0 < Fintype.card (E × Fin (k+1)) := Fintype.card_pos
      rw [Fintype.card_sum]
      exact Nat.lt_add_of_pos_right pos
  have subcase : (A1 ∧ A2 ∧ B1') → (W3Sub ∧ B2) := by
    rintro ⟨a,b,h⟩
    have t : W3Sub := by
      intro V _ _ G _ hc ht hm hn hs hcart hu
      by_cases l : LeafD G
      · exact a.1 V G l
      by_cases cy : CycS G
      · exact a.2 V G cy
      by_cases gt : GenT G
      · exact b V G gt
      exact h V G hc ht hm hn hs hcart hu l cy gt
    exact ⟨t,wave3.2.1 ⟨box,subdiv,t⟩⟩
  have trees : (A1 ∧ Tr') → W3Tree ∧ W2Tree := by
    rintro ⟨a,h⟩
    have t : W3Tree := by
      intro V _ _ G _ ht hv hd hc hs he hu
      by_cases l : LeafD G
      · exact a.1 V G l
      exact h V G ht hv hd hc hs he hu l
    exact ⟨t,wave3.2.2.1 ⟨tree,t⟩⟩
  have middle : (A1 ∧ A2 ∧ A3 ∧ B2') → W2Mid := by
    rintro ⟨a,b,lx,h⟩
    -- The disjunction stays valid as we descend from a subdivision to its base.
    have aux : ∀ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj], Fintype.card V = N → G.Connected → ¬ G.IsTree →
        (4 ≤ G.maxDegree ∨ 3 ≤ G.minDegree) → AM G := by
      intro N
      refine Nat.strong_induction_on N ?_
      intro n ih V _ _ G _ size hc ht hd
      have count := wave1.1 V G hc ht
      by_cases rg : ∃ d : ℕ, G.IsRegularOfDegree d
      · obtain ⟨d,rd⟩ := rg
        exact reg V G d (wave1.2.1 V G d hc count rd) rd
      have dm : 4 ≤ G.maxDegree := by
        by_contra! sm
        apply rg
        refine ⟨3,fun v => ?_⟩
        have up := G.degree_le_maxDegree v
        have lo := G.minDegree_le_degree v
        omega
      by_cases close : Fintype.card V ≤ G.maxDegree + 3
      · exact high V G hc count close
      by_cases mp : G.IsCompleteMultipartite
      · exact multi V G hc mp count
      by_cases large : 4182 * Fintype.card V ≤ 2 * G.edgeFinset.card
      · obtain ⟨no,z⟩ := wave2.1 V G hc count
        exact eccl V G no (by omega) large
      by_cases bad : G.IsBipartite ∧ 15 ≤ G.minDegree
      · exact bip V G bad.1 bad.2
      have bp : G.IsBipartite → G.minDegree < 15 :=
        fun hb => lt_of_not_ge (fun z => bad ⟨hb,z⟩)
      by_cases prod : RegProd SimpleGraph.boxProd G
      · obtain ⟨m₁,m₂,H,K,_,k,hm,_,hk,rK,⟨e⟩⟩ := prod
        apply (transfer _ _ G _ ⟨e⟩).mpr
        exact box.1 _ _ H K k (e.connected_iff.mp hc).ofBoxProdLeft
          (by rw [Fintype.card_fin];exact hm) hk rK
      by_cases ur : UReg G
      · obtain ⟨m,H,_,d,k,h4,h1,rH,he⟩ := ur
        apply (transfer _ _ G _ he).mpr
        exact subdiv.1 _ H (fun u v => H.Adj u v ∧ u < v) d k (orient m H) (.inr ⟨h4,h1⟩) rH
      by_cases um : UMin G
      · obtain ⟨m,H,_,k,hm,mind,k2,kp,⟨e⟩⟩ := um
        obtain ⟨conn,nt,smaller⟩ := collapse m H k hm mind (e.connected_iff.mp hc)
        have sl : Fintype.card (Fin m) < n :=
          smaller.trans_eq ((Fintype.card_congr e.toEquiv).symm.trans size)
        have ihh : AM H := ih _ sl _ H rfl conn nt (.inr mind)
        apply (transfer _ _ G _ ⟨e⟩).mpr
        exact subdiv.2 _ H (fun u v => H.Adj u v ∧ u < v) k (orient m H) ihh mind k2 kp
      by_cases le : LeafD G
      · exact a.1 V G le
      by_cases cy : CycS G
      · exact a.2 V G cy
      by_cases gt : GenT G
      · exact b V G gt
      by_cases rp : RegProd lexProd G
      · obtain ⟨m₁,m₂,H,K,_,k,hm,hn,hk,rK,he⟩ := rp
        apply (transfer _ _ G _ he).mpr
        exact lx _ _ H K k (by rw [Fintype.card_fin];exact hm)
          (by rw [Fintype.card_fin];exact hn) hk rK
      exact h V G hc ht rg mp dm (lt_of_not_ge close) (lt_of_not_ge large) bp prod ur um le cy gt rp
    intro V _ _ G _ hc ht _ _ hm _ _ _
    exact aux _ V G rfl hc ht (.inl hm)
  refine ⟨subcase,middle,trees,?_,⟨⟨?_,?_,?_⟩,⟨?_,?_⟩⟩⟩
  · rintro ⟨a,b,l,h,j,t⟩
    exact wave3.2.2.2.1 ⟨box,subdiv,tree,(subcase ⟨a,b,h⟩).1,
      (trees ⟨a,t⟩).1,middle ⟨a,b,l,j⟩⟩
  · intro old V _ _ G _ hc ht hm hn hs hcart hu _ _ _
    exact old V G hc ht hm hn hs hcart hu
  · intro old V _ _ G _ hc ht hm _ _ _ _ _ _ _
    exact old V G hc ht hm
  · intro old V _ _ G _ hc ht _ _ _ _ _ _ _ _
    exact old V G hc (wave1.1 V G hc ht)
  · intro old V _ _ G _ hc ht rg mp dm far sparse bp _ _ _ _ _ _ _
    exact old V G hc ht rg mp dm far sparse bp
  · intro old V _ _ G _ hc ht _ _ _ _ _ _ _ _ _ _ _ _ _
    exact old V G hc (wave1.1 V G hc ht)
