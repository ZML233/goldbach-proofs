module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.SpinLeaves
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

section

public section

namespace DiameterSix.UniformLeafExtension

open SimpleGraph Graph


theorem iso {U L : Type*} [Fintype L] (T : SimpleGraph U) (parent : L → U) (r : ℕ)
    (h : ∀ u, ∃ inst : Fintype {l : L // parent l = u}, @Fintype.card _ inst = r) :
    Nonempty (attachLeaves T parent ≃g attachLeaves T (Prod.fst : U × Fin r → U)) := by
  classical
  let fiber (u : U) : {l : L // parent l = u} ≃ Fin r :=
    letI := (h u).choose
    Fintype.equivFinOfCardEq (h u).choose_spec
  let labels : L ≃ U × Fin r :=
    (Equiv.sigmaFiberEquiv parent).symm.trans (Equiv.sigmaEquivProdOfEquiv fiber)
  have hp (l : L) : (labels l).1 = parent l := rfl
  let equiv := Equiv.sumCongr (Equiv.refl U) labels
  refine ⟨⟨equiv, ?_⟩⟩
  intro a b
  cases a <;> cases b <;> simp [equiv, attachLeaves, hp]

theorem core_isTree {V : Type*} [Fintype V] (G : SimpleGraph V) (hg : G.IsTree)
    (hn : 2 < Fintype.card V) : (prunedGraph G).IsTree := by
  classical
  have hc : (prunedGraph G).Connected := by
    letI : Nonempty (CoreVertices G) := by
      obtain ⟨v⟩ := hg.connected.nonempty
      by_cases hv : originalLeaf G v
      · exact ⟨originalParent G hg.connected hn ⟨v, hv⟩⟩
      · exact ⟨⟨v, hv⟩⟩
    refine ⟨hg.connected.preconnected.induce_of_degree_eq_one ?_⟩
    intro v hv
    have hl : originalLeaf G v := Classical.not_not.mp hv
    intro a ha b hb
    exact hl.unique ha hb
  let embedding : (prunedGraph G) ↪g G := SimpleGraph.Embedding.induce _
  exact ⟨hc, fun _ w hw => hg.isAcyclic (w.map embedding.toHom)
    ((Walk.isCycle_map_iff_of_injective embedding.injective).mpr hw)⟩

noncomputable abbrev parentFiberEquiv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : G.Connected) (hn : 2 < Fintype.card (Fin n)) (u : CoreVertices G) :
    {l : OriginalLeaves G // originalParent G hc hn l = u} ≃
      ↥(Finset.univ.filter fun w : Fin n => G.Adj u.val w ∧ G.degree w = 1) := by
  classical
  refine ⟨fun l => ⟨l.val.val, ?_⟩, fun w => ⟨⟨w.val, ?_⟩, ?_⟩, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have ha : G.Adj l.val.val (originalParent G hc hn l.val).val :=
        l.val.property.exists.choose_spec
      rw [l.property] at ha
      exact ha.symm
    · exact degree_eq_one_iff_existsUnique_adj.mpr l.val.property
  · exact degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp w.property).2.2
  · apply Subtype.ext
    have hl : originalLeaf G w.val :=
      degree_eq_one_iff_existsUnique_adj.mp (Finset.mem_filter.mp w.property).2.2
    exact hl.unique hl.exists.choose_spec (Finset.mem_filter.mp w.property).2.1.symm
  · intro l
    exact Subtype.ext (Subtype.ext rfl)
  · intro w
    exact Subtype.ext rfl

theorem from_original {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hn : 2 < n)
    (h : ∀ u : Fin n, 2 ≤ G.degree u →
      (Finset.univ.filter fun w => G.Adj u w ∧ G.degree w = 1).card = r) :
    Nonempty (G ≃g attachLeaves (prunedGraph G) (Prod.fst : CoreVertices G × Fin r → CoreVertices G)) := by
  classical
  have hcard : 2 < Fintype.card (Fin n) := by simpa using hn
  haveI : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  obtain ⟨f⟩ := iso (prunedGraph G) (originalParent G hc hcard) r (by
    intro u
    have hpos := hc.preconnected.degree_pos_of_nontrivial u.val
    have hne : G.degree u.val ≠ 1 :=
      fun he => u.property (degree_eq_one_iff_existsUnique_adj.mp he)
    refine ⟨inferInstance, ?_⟩
    refine (Fintype.card_congr (parentFiberEquiv G hc hcard u)).trans ?_
    rw [Fintype.card_coe]
    exact h u.val (by omega))
  exact ⟨(pruningIso G hc hcard).symm.trans f⟩

abbrev extensionCongr {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : G ≃g H) (r : ℕ) :
    attachLeaves G (Prod.fst : U × Fin r → U) ≃g
      attachLeaves H (Prod.fst : V × Fin r → V) := by
  let e := f.toEquiv.sumCongr (f.toEquiv.prodCongr (Equiv.refl (Fin r)))
  refine ⟨e, ?_⟩
  intro u v
  cases u <;> cases v <;> simp [e, attachLeaves, f.map_adj_iff]

theorem reconstruct_of_core_iso {n m r : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin m)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hg : G.Connected) (hh : H.Connected) (hn : 2 < n) (hm : 2 < m)
    (hG : ∀ u, 2 ≤ G.degree u →
      (Finset.univ.filter fun w => G.Adj u w ∧ G.degree w = 1).card = r)
    (hH : ∀ u, 2 ≤ H.degree u →
      (Finset.univ.filter fun w => H.Adj u w ∧ H.degree w = 1).card = r)
    (he : Nonempty (prunedGraph G ≃g prunedGraph H)) : Nonempty (G ≃g H) := by
  obtain ⟨g⟩ := from_original G hg hn hG
  obtain ⟨h⟩ := from_original H hh hm hH
  obtain ⟨e⟩ := he
  exact ⟨g.trans ((extensionCongr e r).trans h.symm)⟩

end DiameterSix.UniformLeafExtension
end
end

section

public section

namespace DiameterSix
open Classical
open SimpleGraph Graph
noncomputable section

theorem tree_path_dist {V : Type*} {G : SimpleGraph V} (g : G.IsTree)
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q,hq,he⟩ := (g.connected a b).exists_path_of_dist
  have hs := g.isAcyclic.subsingleton_path a b |>.elim (⟨p,hp⟩ : G.Path a b) ⟨q,hq⟩
  exact (congrArg (fun z : G.Path a b => z.val.length) hs).trans he

private theorem diam_start_leaf {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (g : G.IsTree) {a b : V} (hn : a ≠ b)
    (hd : G.dist a b = G.diam) : originalLeaf G a := by
  obtain ⟨p,hp,he⟩ := (g.connected a b).exists_path_of_dist
  have np : ¬ p.Nil := by intro hz; exact hn (hp.nil_iff_eq.mp hz)
  refine ⟨p.snd, p.adj_snd np, fun v hv => ?_⟩
  by_cases hs : v ∈ p.support
  · exact g.isAcyclic.eq_snd_of_adj_start hp hv hs
  · have hk := tree_path_dist g (hp.cons hs (h := hv.symm))
    rw [Walk.length_cons, he, hd] at hk
    have hl := dist_le_diam (u := v) (v := b) (connected_iff_ediam_ne_top.mp g.connected)
    omega

theorem original_leaf_neighbor {V : Type*} {G : SimpleGraph V} (a : CoreVertices G)
    (ha : originalLeaf (prunedGraph G) a) : ∃ x : V, originalLeaf G x ∧ G.Adj a.val x := by
  classical
  by_contra! h
  obtain ⟨b,hb,huniq⟩ := ha
  apply a.property
  refine ⟨b.val, hb, ?_⟩
  intro z hz
  have hnl : ¬ originalLeaf G z := fun hl => h z hl hz
  exact congrArg Subtype.val (huniq (⟨z,hnl⟩ : CoreVertices G) hz)

theorem pruned_diam_add_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (g : G.IsTree) (ng : 2 < Fintype.card V) [Nontrivial (CoreVertices G)] :
    (prunedGraph G).diam + 2 ≤ G.diam := by
  classical
  letI : Nonempty V := g.connected.nonempty
  let T := prunedGraph G
  have ht : T.IsTree := UniformLeafExtension.core_isTree G g ng
  obtain ⟨a,b,hab⟩ := T.exists_dist_eq_diam
  have hne : a ≠ b := by
    intro he
    subst b
    exact diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp ht.connected) (by simpa using hab.symm)
  obtain ⟨x,hx,hax⟩ := original_leaf_neighbor a (diam_start_leaf ht hne hab)
  obtain ⟨y,hy,hby⟩ := original_leaf_neighbor b (diam_start_leaf ht hne.symm (by rw [dist_comm]; exact hab))
  have hxy : x ≠ y := by
    intro e
    subst y
    exact hne (Subtype.ext (hx.unique hax.symm hby.symm))
  obtain ⟨p,hp,hd⟩ := (ht.connected a b).exists_path_of_dist
  let f : T ↪g G := SimpleGraph.Embedding.induce _
  let q : G.Walk a.val b.val := p.map f.toHom
  have hq : q.IsPath := (Walk.isPath_map_iff_of_injective f.injective).mpr hp
  have no_leaf {z : V} (hz : originalLeaf G z) : z ∉ q.support := by
    intro hk
    change z ∈ (p.map f.toHom).support at hk
    rw [Walk.support_map] at hk
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hk
    change v.val = z at hv
    exact v.property (hv.symm ▸ hz)
  have hyq : y ∉ (q.cons hax.symm).support := by
    rw [Walk.support_cons, List.mem_cons]
    exact fun hm => hm.elim hxy.symm (no_leaf hy)
  have hl := tree_path_dist g ((hq.cons (no_leaf hx) (h := hax.symm)).concat hyq hby)
  rw [Walk.length_concat, Walk.length_cons] at hl
  have hlen : q.length = T.diam := (p.length_map _).trans (hd.trans hab)
  rw [hlen] at hl
  exact hl.trans_le (dist_le_diam (connected_iff_ediam_ne_top.mp g.connected))


theorem diam_le_pruned_add_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (g : G.IsTree) (ng : 2 < Fintype.card V) :
    G.diam ≤ (prunedGraph G).diam + 2 := by
  classical
  letI : Nonempty V := g.connected.nonempty
  let T := prunedGraph G
  have ht : T.IsTree := UniformLeafExtension.core_isTree G g ng
  let close (v : V) : CoreVertices G :=
    if hl : originalLeaf G v then originalParent G g.connected ng ⟨v,hl⟩ else ⟨v,hl⟩
  have near (v : V) : G.dist v (close v).val ≤ 1 := by
    unfold close
    split
    · have h : G.Adj v (originalParent G g.connected ng ⟨v,‹originalLeaf G v›⟩).val :=
        (show originalLeaf G v from ‹originalLeaf G v›).exists.choose_spec
      rw [dist_eq_one_iff_adj.mpr h]
    · simp
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  letI : Nonempty (CoreVertices G) := ht.connected.nonempty
  let f : T ↪g G := SimpleGraph.Embedding.induce _
  have hl : G.dist (close a).val (close b).val ≤ T.dist (close a) (close b) :=
    f.toHom.dist_le (ht.connected (close a) (close b))
  have hc := dist_le_diam (u := close a) (v := close b) (connected_iff_ediam_ne_top.mp ht.connected)
  have lhs := near a
  have rhs := near b
  rw [dist_comm] at rhs
  have e := g.connected.dist_triangle (u := a) (v := (close a).val) (w := b)
  have d := g.connected.dist_triangle (u := (close a).val) (v := (close b).val) (w := b)
  change G.diam ≤ T.diam + 2
  omega

theorem pruned_diam_eq_of_three_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (g : G.IsTree) (hd : 3 ≤ G.diam) :
    ∃ ng : 2 < Fintype.card V, (prunedGraph G).diam + 2 = G.diam := by
  classical
  letI : Nonempty V := g.connected.nonempty
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,hpd⟩ := (g.connected a b).exists_path_of_dist
  have hn := hp.length_lt_natCard
  rw [hpd, hab, Nat.card_eq_fintype_card] at hn
  have hcard : 2 < Fintype.card V := by omega
  have he := diam_le_pruned_add_two g hcard
  haveI : Nontrivial (CoreVertices G) := by
    by_contra! hs
    have hz : (prunedGraph G).diam = 0 := diam_eq_zero.mpr (Or.inr hs)
    omega
  exact ⟨hcard, le_antisymm (pruned_diam_add_two_le g hcard) he⟩


theorem pruned_card_eq_two_of_diam_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (g : G.IsTree) (hd : G.diam = 3) :
    Fintype.card (CoreVertices G) = 2 := by
  classical
  obtain ⟨ng,he⟩ := pruned_diam_eq_of_three_le g hd.ge
  let T := prunedGraph G
  have ht : T.IsTree := UniformLeafExtension.core_isTree G g ng
  letI : Nonempty (CoreVertices G) := ht.connected.nonempty
  change T.diam + 2 = G.diam at he
  have dt : T.diam = 1 := by omega
  haveI : Nontrivial (CoreVertices G) := by
    by_contra! hs
    have hz : T.diam = 0 := diam_eq_zero.mpr (Or.inr hs)
    omega
  have htop := diam_eq_one.mp dt
  obtain ⟨a,b,hab⟩ := exists_pair_ne (CoreVertices G)
  have ha : T.Adj a b := by rw [htop]; exact hab
  have all : (Finset.univ : Finset (CoreVertices G)) = {a,b} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_contra! hc
    have ac : T.Adj a c := by rw [htop]; exact hc.1.symm
    have bc : T.Adj b c := by rw [htop]; exact hc.2.symm
    exact ht.dist_ne_of_adj a bc ((dist_eq_one_iff_adj.mpr ha).trans (dist_eq_one_iff_adj.mpr ac).symm)
  have hcard := congrArg Finset.card all
  simpa [Finset.card_insert_of_notMem (show a ∉ ({b} : Finset (CoreVertices G)) by simpa)] using hcard

end
end DiameterSix
end
end
