module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Multiset

section

public section


noncomputable section
open Classical Finset SimpleGraph

namespace DiameterSix.Graph

abbrev powerCoeff {R σ : Type*} [CommSemiring R] (d : σ →₀ ℕ) (p : MvPolynomial σ R) : R :=
  p.coeff d

variable {V : Type*} {G : SimpleGraph V}


theorem reachable_delete_iff_avoids (hG : G.IsTree) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (D : Set (Sym2 V)) :
    (G.deleteEdges D).Reachable u v ↔ ∀ e ∈ p.edges, e ∉ D := by
  classical
  constructor
  · intro hr
    obtain ⟨q, hq⟩ := hr.exists_isPath
    have hsub : ∀ e ∈ q.edges, e ∈ G.edgeSet := by
      intro e he
      have he' := q.edges_subset_edgeSet he
      rw [edgeSet_deleteEdges] at he'
      exact he'.1
    have heq : q.transfer G hsub = p :=
      congrArg Subtype.val
        (hG.isAcyclic.path_unique ⟨q.transfer G hsub, hq.transfer hsub⟩ ⟨p, hp⟩)
    intro e he
    rw [← heq, Walk.edges_transfer] at he
    have he' := q.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at he'
    exact he'.2
  · intro h
    exact (p.toDeleteEdges D h).reachable


theorem count_connected_cuts [Fintype G.edgeSet] (hG : G.IsTree) (u v : V) (k : ℕ) :
    ((G.edgeFinset.powersetCard k).filter
      (fun D : Finset (Sym2 V) => (G.deleteEdges (↑D)).Reachable u v)).card =
    (G.edgeFinset.card - G.dist u v).choose k := by
  classical
  obtain ⟨p, hp, hd⟩ := hG.connected.exists_path_of_dist u v
  have hpath : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hsize : p.edges.toFinset.card = G.dist u v := by
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges, hd]
  have hcuts : (G.edgeFinset.powersetCard k).filter
      (fun D : Finset (Sym2 V) => (G.deleteEdges (↑D)).Reachable u v) =
      (G.edgeFinset \ p.edges.toFinset).powersetCard k := by
    ext D
    simp only [mem_filter, mem_powersetCard, reachable_delete_iff_avoids hG p hp]
    constructor
    · rintro ⟨⟨hE, hcard⟩, havoid⟩
      exact ⟨fun e he => mem_sdiff.mpr
        ⟨hE he, fun hp' => havoid e (List.mem_toFinset.mp hp') he⟩, hcard⟩
    · rintro ⟨hE, hcard⟩
      exact ⟨⟨fun e he => (mem_sdiff.mp (hE he)).1, hcard⟩,
        fun e he hD => (mem_sdiff.mp (hE hD)).2 (List.mem_toFinset.mpr he)⟩
  rw [hcuts, card_powersetCard, card_sdiff_of_subset hpath, hsize]

variable [Fintype V]


abbrev componentSizes (H : SimpleGraph V) : Multiset ℕ := by
  classical
  exact (univ.image H.connectedComponentMk).val.map
    (fun c => (univ.filter (fun u => H.connectedComponentMk u = c)).card)


theorem componentSizes_square_sum (H : SimpleGraph V) :
    ((componentSizes H).map (fun n => n ^ 2)).sum =
    ∑ u : V, ∑ v : V, if H.Reachable u v then 1 else 0 := by
  classical
  let f := H.connectedComponentMk
  let a := fun c => (univ.filter (fun u => f u = c)).card
  have ha (u : V) : a (f u) = ∑ v : V, if H.Reachable u v then 1 else 0 := by
    change (univ.filter (fun v => H.connectedComponentMk v = H.connectedComponentMk u)).card = _
    simp only [ConnectedComponent.eq, card_filter]
    apply sum_congr rfl
    intro v _
    rw [reachable_comm]
  calc
    _ = ∑ c ∈ univ.image f, (a c)^2 := by
      simp [componentSizes, f, a, sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]
    _ = ∑ c ∈ univ.image f, ∑ u ∈ univ.filter (fun u => f u = c), a c := by
      apply sum_congr rfl
      intro c _
      simp [pow_two, a]
    _ = ∑ u : V, a (f u) :=
      sum_fiberwise_of_maps_to' (fun i hi => mem_image_of_mem f hi) a
    _ = _ := sum_congr rfl (fun u _ => ha u)


abbrev cutPartitions (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    Multiset (Multiset ℕ) :=
  (G.edgeFinset.powersetCard k).val.map
    (fun D : Finset (Sym2 V) => componentSizes (G.deleteEdges (↑D)))


theorem cut_pair_moment [Fintype G.edgeSet] (hG : G.IsTree) (k : ℕ) :
    ((cutPartitions G k).map (fun p => (p.map (fun n => n^2)).sum)).sum =
    ∑ u : V, ∑ v : V, (G.edgeFinset.card - G.dist u v).choose k := by
  classical
  calc
    _ = ∑ D ∈ G.edgeFinset.powersetCard k,
          ((componentSizes (G.deleteEdges (↑D))).map (fun n => n^2)).sum := by
      simp only [cutPartitions, componentSizes, sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]
    _ = ∑ D ∈ G.edgeFinset.powersetCard k, ∑ u : V, ∑ v : V,
          if (G.deleteEdges (↑D)).Reachable u v then 1 else 0 := by
      simp_rw [componentSizes_square_sum]
    _ = ∑ u : V, ∑ v : V, ∑ D ∈ G.edgeFinset.powersetCard k,
          if (G.deleteEdges (↑D)).Reachable u v then 1 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      simpa only [card_filter] using count_connected_cuts hG u v k


theorem choose_transform_injective (m : ℕ) (f g : ℕ → ℕ)
    (h : ∀ k, ∑ d ∈ range (m+1), f d * (m-d).choose k =
              ∑ d ∈ range (m+1), g d * (m-d).choose k) :
    ∀ d ≤ m, f d = g d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have hm := h (m - d)
    have hmem : d ∈ range (m+1) := by simp; omega
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem,
      Nat.choose_self, mul_one, mul_one] at hm
    have rest : ∑ i ∈ (range (m + 1)).erase d, f i * (m-i).choose (m-d) =
        ∑ i ∈ (range (m + 1)).erase d, g i * (m-i).choose (m-d) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hne, him⟩ := mem_erase.mp hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih i hlt (by omega)]
      · have hi' := mem_range.mp him
        rw [Nat.choose_eq_zero_of_lt (by omega : m-i < m-d), mul_zero, mul_zero]
    omega


abbrev distanceCount (G : SimpleGraph V) (d : ℕ) : ℕ :=
  (univ.filter (fun a : V × V => G.dist a.1 a.2 = d)).card

private theorem group_distances [Fintype G.edgeSet] (hG : G.IsTree) (k : ℕ) :
    ∑ u : V, ∑ v : V, (G.edgeFinset.card - G.dist u v).choose k =
    ∑ d ∈ range (G.edgeFinset.card + 1), distanceCount G d * (G.edgeFinset.card-d).choose k := by
  classical
  let m := G.edgeFinset.card
  let f := fun a : V × V => G.dist a.1 a.2
  have bound (a : V × V) : f a ≤ m := by
    obtain ⟨p, hp, hd⟩ := hG.connected.exists_path_of_dist a.1 a.2
    change G.dist a.1 a.2 ≤ G.edgeFinset.card
    rw [← hd]
    exact hp.isTrail.length_le_card_edgeFinset
  calc
    _ = ∑ a : V × V, (m-f a).choose k := (Fintype.sum_prod_type _).symm
    _ = ∑ d ∈ range (m+1), ∑ a ∈ univ.filter (fun a => f a = d), (m-d).choose k :=
      (sum_fiberwise_of_maps_to' (fun a _ => mem_range.mpr (by have := bound a; omega))
        (fun d => (m-d).choose k)).symm
    _ = _ := by simp [distanceCount, f, m]

private theorem distanceCount_above_edges [Fintype G.edgeSet] (hG : G.IsTree) {d : ℕ}
    (hlt : G.edgeFinset.card < d) : distanceCount G d = 0 := by
  classical
  apply card_eq_zero.mpr
  apply filter_false_of_mem
  intro a _
  obtain ⟨p, hp, plen⟩ := hG.connected.exists_path_of_dist a.1 a.2
  have hle := hp.isTrail.length_le_card_edgeFinset
  omega


theorem distanceCount_eq_of_cutPartitions_eq {W : Type*} [Fintype W]
    {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (hn : Fintype.card V = Fintype.card W)
    (h : ∀ k, cutPartitions G k = cutPartitions H k) (d : ℕ) :
    distanceCount G d = distanceCount H d := by
  classical
  have hE : G.edgeFinset.card = H.edgeFinset.card := by
    have h1 := hG.card_edgeFinset
    have h2 := hH.card_edgeFinset
    omega
  by_cases hd : d ≤ G.edgeFinset.card
  · apply choose_transform_injective G.edgeFinset.card _ _ _ d hd
    intro k
    rw [← group_distances hG, ← cut_pair_moment hG, h k, cut_pair_moment hH,
      group_distances hH, ← hE]
  · rw [distanceCount_above_edges hG (by omega), distanceCount_above_edges hH (by omega)]

private theorem distanceCount_pos (T : SimpleGraph V) (d : ℕ) :
    0 < distanceCount T d ↔ ∃ u v, T.dist u v = d := by
  classical
  simp [distanceCount, card_pos, Finset.Nonempty, Prod.exists]


theorem diam_eq_of_cutPartitions_eq {W : Type*} [Fintype W]
    {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (hG : G.IsTree) (hH : H.IsTree) (hn : Fintype.card V = Fintype.card W)
    (h : ∀ k, cutPartitions G k = cutPartitions H k) : G.diam = H.diam := by
  classical
  letI := hG.connected.nonempty
  letI := hH.connected.nonempty
  have same := distanceCount_eq_of_cutPartitions_eq hG hH hn h
  apply le_antisymm
  · obtain ⟨x,y,hd⟩ := G.exists_dist_eq_diam
    have hpos := (distanceCount_pos G G.diam).mpr ⟨x,y,hd⟩
    rw [same] at hpos
    obtain ⟨a,b,he⟩ := (distanceCount_pos H _).mp hpos
    rw [← he]
    exact dist_le_diam (connected_iff_ediam_ne_top.mp hH.connected)
  · obtain ⟨x,y,hd⟩ := H.exists_dist_eq_diam
    have hpos := (distanceCount_pos H H.diam).mpr ⟨x,y,hd⟩
    rw [← same] at hpos
    obtain ⟨a,b,he⟩ := (distanceCount_pos G _).mp hpos
    rw [← he]
    exact dist_le_diam (connected_iff_ediam_ne_top.mp hG.connected)

section Coloring

variable {K R : Type*} [Fintype K] [CommRing R]


abbrev chromaticEval (G : SimpleGraph V) (x : K → R) : R :=
  ∑ c : V → K, if ∀ u v, G.Adj u v → c u ≠ c v then ∏ u, x (c u) else 0

omit [Fintype V] [Fintype K] in
private theorem monochrome_walk {H : SimpleGraph V} {c : V → K}
    (h : ∀ u v, H.Adj u v → c u = c v) {u v : V} (p : H.Walk u v) : c u = c v := by
  induction p with
  | nil => rfl
  | cons h' _ ih => exact (h _ _ h').trans ih


theorem sum_component_colorings (H : SimpleGraph V) [Fintype H.ConnectedComponent]
    (W : (V → K) → R) :
    (∑ g : H.ConnectedComponent → K, W (g ∘ H.connectedComponentMk)) =
    ∑ c : V → K, if ∀ u v, H.Adj u v → c u = c v then W c else 0 := by
  classical
  rw [← sum_filter]
  apply sum_bij (fun g _ => g ∘ H.connectedComponentMk)
  · intro g _
    exact mem_filter.mpr ⟨mem_univ _, fun u v huv =>
      congrArg g (ConnectedComponent.sound huv.reachable)⟩
  · intro g _ g' _ he
    funext C
    obtain ⟨u,rfl⟩ := Quot.mk_surjective C
    exact congrFun he u
  · intro c hc
    have hmono := (mem_filter.mp hc).2
    let g : H.ConnectedComponent → K := Quot.lift c
      (fun _ _ (hr : H.Reachable _ _) => monochrome_walk hmono hr.some)
    exact ⟨g, mem_univ _, rfl⟩
  · intro g _
    rfl


theorem component_power_sums (H : SimpleGraph V) (x : K → R) :
    (∑ c : V → K, if ∀ u v, H.Adj u v → c u = c v then ∏ u, x (c u) else 0) =
      ((componentSizes H).map (fun n => ∑ k, x k ^ n)).prod := by
  classical
  let f := H.connectedComponentMk
  let a := fun c => (univ.filter (fun u => f u = c)).card
  have sur : Function.Surjective f := Quot.mk_surjective
  letI : Fintype H.ConnectedComponent := Fintype.ofSurjective f sur
  have im : univ.image f = univ := image_univ_of_surjective sur
  symm
  calc
    _ = ∏ C : H.ConnectedComponent, ∑ k : K, x k ^ a C := by
      change (((univ.image f).val.map a).map _).prod = _
      rw [im, Multiset.map_map]
      rfl
    _ = ∑ g : H.ConnectedComponent → K, ∏ C, x (g C) ^ a C := Fintype.prod_sum _
    _ = ∑ g : H.ConnectedComponent → K, ∏ u, x (g (f u)) := by
      apply sum_congr rfl
      intro g _
      have fib := prod_fiberwise_of_maps_to' (s := univ) (t := univ)
        (g := f) (fun i _ => mem_univ _) (fun C => x (g C))
      simpa [a] using fib
    _ = _ := sum_component_colorings H (fun c => ∏ u, x (c u))


theorem chromaticEval_power_sums (G : SimpleGraph V) [Fintype G.edgeSet] (x : K → R) :
    chromaticEval G x =
      ∑ F ∈ G.edgeFinset.powerset, (-1 : R)^F.card *
        ((componentSizes (fromEdgeSet (F : Set (Sym2 V)))).map (fun n => ∑ k, x k ^ n)).prod := by
  classical
  let mono := fun (c : V → K) (e : Sym2 V) => (e.map c).IsDiag
  have proper (c : V → K) :
      (∀ u v, G.Adj u v → c u ≠ c v) ↔ ∀ e ∈ G.edgeFinset, ¬mono c e := by
    simp [Sym2.forall, mono]
  have edgeMono (c : V → K) (F : Finset (Sym2 V)) (hF : F ⊆ G.edgeFinset) :
      (∀ e ∈ F, mono c e) ↔ ∀ u v, (fromEdgeSet (↑F)).Adj u v → c u = c v := by
    constructor
    · intro hm u v hadj
      exact Sym2.mk_isDiag_iff.mp (hm s(u,v) hadj.1)
    · intro hm e
      induction e using Sym2.ind with
      | _ u v =>
        intro he
        exact Sym2.mk_isDiag_iff.mpr (hm u v ⟨he, (mem_edgeFinset.mp (hF he) : G.Adj u v).ne⟩)
  have sieve (c : V → K) :
      (if ∀ u v, G.Adj u v → c u ≠ c v then (1:R) else 0) =
      ∑ F ∈ G.edgeFinset.powerset, (-1:R)^F.card * (if ∀ e ∈ F, mono c e then 1 else 0) := by
    simp only [proper c]
    calc
      _ = ∏ e ∈ G.edgeFinset, (if ¬mono c e then (1:R) else 0) := by
        rw [prod_boole]
        by_cases h : ∀ e ∈ G.edgeFinset, ¬mono c e <;> simp [h]
      _ = ∏ e ∈ G.edgeFinset, (1 - (if mono c e then (1:R) else 0)) := by
        apply prod_congr rfl
        intro e _
        by_cases h : mono c e <;> simp [h]
      _ = _ := by
        rw [prod_sub]
        apply sum_congr rfl
        intro F _
        simp only [prod_const_one, mul_one]
        congr 1
        by_cases h : ∀ e ∈ F, mono c e
        · rw [if_pos h]
          exact prod_eq_one (fun e he => if_pos (h e he))
        · rw [if_neg h]
          push_neg at h
          obtain ⟨e,he,hbad⟩ := h
          exact prod_eq_zero he (if_neg hbad)
  calc
    _ = ∑ c : V → K, ((if ∀ u v, G.Adj u v → c u ≠ c v then (1:R) else 0) *
          ∏ u, x (c u)) := by
      apply sum_congr rfl
      intro c _
      split_ifs <;> simp_all [chromaticEval]
    _ = ∑ c : V → K, ∑ F ∈ G.edgeFinset.powerset,
          (-1:R)^F.card * (if ∀ e ∈ F, mono c e then ∏ u, x (c u) else 0) := by
      apply sum_congr rfl
      intro c _
      rw [sieve, sum_mul]
      apply sum_congr rfl
      intro F _
      split_ifs <;> simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro F hF
      rw [← mul_sum, ← component_power_sums]
      congr 1
      apply sum_congr rfl
      intro c _
      simp only [edgeMono c F (mem_powerset.mp hF)]
      split <;> simp_all

end Coloring


theorem component_edge_card_add_one (H : SimpleGraph V) (hH : H.IsAcyclic)
    (C : H.ConnectedComponent) :
    (H.edgeFinset.filter (fun e => H.connectedComponentMk e.out.1 = C)).card + 1 =
      (univ.filter (fun v => H.connectedComponentMk v = C)).card := by
  classical
  let f := H.connectedComponentMk
  let g := fun e : Sym2 V => f e.out.1
  change (H.edgeFinset.filter (fun e => g e = C)).card + 1 = (univ.filter (fun v => f v = C)).card
  let em : H.induce C.supp ↪g H := SimpleGraph.Embedding.induce C.supp
  have ht : (H.induce C.supp).IsTree :=
    ⟨C.connected_toSimpleGraph, fun _ p hp =>
      hH (p.map em.toHom) ((Walk.map_isCycle_iff_of_injective em.injective).mpr hp)⟩
  have edges : H.edgeFinset.filter (fun e => g e = C) =
      H.edgeFinset ∩ C.supp.toFinset.sym2 := by
    ext e
    simp only [mem_filter, mem_inter, and_congr_right_iff]
    intro he
    have hrep : s(e.out.1,e.out.2) = e := by
      simpa only [Sym2.mk, Prod.mk.eta] using e.out_eq
    have hadj : H.Adj e.out.1 e.out.2 := by
      change s(e.out.1, e.out.2) ∈ H.edgeSet
      rw [hrep]
      exact mem_edgeFinset.mp he
    have heq : f e.out.1 = f e.out.2 := ConnectedComponent.sound hadj.reachable
    calc
      g e = C ↔ e.out.1 ∈ C.supp ∧ e.out.2 ∈ C.supp := by
        change f e.out.1 = C ↔ f e.out.1 = C ∧ f e.out.2 = C
        rw [heq, and_self]
      _ ↔ s(e.out.1,e.out.2) ∈ C.supp.toFinset.sym2 := by
        simp only [mk_mem_sym2_iff, Set.mem_toFinset]
      _ ↔ _ := by rw [hrep]
  have horder : Fintype.card C.supp = (univ.filter (fun v => f v = C)).card :=
    Fintype.card_of_subtype _ (fun v => by simp [f])
  rw [edges, ← map_edgeFinset_induce, card_map, ht.card_edgeFinset, horder]


theorem forest_edge_component_card (H : SimpleGraph V) (hH : H.IsAcyclic) :
    Nat.card H.edgeSet + (componentSizes H).card = Fintype.card V := by
  classical
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  let f := H.connectedComponentMk
  let comp := univ.image f
  let g := fun e : Sym2 V => f e.out.1
  have vertices := card_eq_sum_card_fiberwise
    (s := (univ : Finset V)) (t := comp) (fun v hv => mem_image_of_mem f hv)
  have edgeCount := card_eq_sum_card_fiberwise
    (s := H.edgeFinset) (t := comp) (f := g) (fun e _ => mem_image_of_mem f (mem_univ _))
  have ccard : (componentSizes H).card = comp.card := by
    change (Multiset.map _ comp.val).card = _
    rw [Multiset.card_map]
    rfl
  calc
    _ = ∑ c ∈ comp, ((H.edgeFinset.filter (fun e => g e = c)).card + 1) := by
      rw [sum_add_distrib, ← edgeCount, ccard]
      simp
    _ = ∑ c ∈ comp, (univ.filter (fun v => f v = c)).card :=
      sum_congr rfl (fun c _ => component_edge_card_add_one H hH c)
    _ = _ := by simpa only [card_univ] using vertices.symm


theorem componentSizes_card_delete [Fintype G.edgeSet] (hG : G.IsTree)
    (D : Finset (Sym2 V)) (hD : D ⊆ G.edgeFinset) :
    (componentSizes (G.deleteEdges (↑D))).card = D.card + 1 := by
  classical
  have ac : (G.deleteEdges (↑D)).IsAcyclic :=
    fun _ p hp => hG.isAcyclic (p.mapLe (G.deleteEdges_le _)) (hp.mapLe (G.deleteEdges_le _))
  have forest := forest_edge_component_card (G.deleteEdges (↑D)) ac
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, edgeFinset_deleteEdges, card_sdiff_of_subset hD] at forest
  have ht := hG.card_edgeFinset
  have hle := card_le_card hD
  omega


abbrev cutShapes (G : SimpleGraph V) [Fintype G.edgeSet] : Multiset (Multiset ℕ) :=
  G.edgeFinset.powerset.val.map
    (fun D : Finset (Sym2 V) => componentSizes (G.deleteEdges (↑D)))

omit [Fintype V] in

theorem delete_complement_eq_retained [Fintype G.edgeSet] (F : Finset (Sym2 V))
    (hF : F ⊆ G.edgeFinset) : G.deleteEdges (↑(G.edgeFinset \ F)) = fromEdgeSet (F : Set (Sym2 V)) := by
  classical
  ext u v
  simp only [deleteEdges_adj, fromEdgeSet_adj, Finset.mem_coe, mem_sdiff]
  have eqv : s(u,v) ∈ G.edgeFinset ↔ G.Adj u v := mem_edgeFinset
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨?_,ha.ne⟩
    by_contra hc
    exact h ⟨eqv.mpr ha,hc⟩
  · rintro ⟨hf,_⟩
    exact ⟨eqv.mp (hF hf), fun h => h.2 hf⟩

private theorem cutPartitions_from_shapes [Fintype G.edgeSet] (hG : G.IsTree) (k : ℕ) :
    cutPartitions G k = (cutShapes G).filter (fun p => p.card = k+1) := by
  classical
  simp only [cutShapes, cutPartitions, Multiset.filter_map, powersetCard_eq_filter,
    ← filter_val]
  apply congrArg
  apply congrArg Finset.val
  apply filter_congr
  intro D hD
  change D.card = k ↔ (componentSizes (G.deleteEdges (↑D))).card = k + 1
  rw [componentSizes_card_delete hG D (mem_powerset.mp hD)]
  omega

private theorem componentSizes_sum (H : SimpleGraph V) :
    (componentSizes H).sum = Fintype.card V := by
  classical
  have hp := card_eq_sum_card_fiberwise
    (s := (univ : Finset V)) (t := univ.image H.connectedComponentMk)
    (fun v hv => mem_image_of_mem H.connectedComponentMk hv)
  simpa only [componentSizes, sum_eq_multiset_sum, card_univ] using hp.symm

private theorem order_of_shape [Fintype G.edgeSet] {p : Multiset ℕ} (hp : p ∈ cutShapes G) :
    p.sum = Fintype.card V := by
  obtain ⟨D, _, rfl⟩ := Multiset.mem_map.mp hp
  exact componentSizes_sum _


abbrev signedPowerCoeff (G : SimpleGraph V) [Fintype G.edgeSet] (p : Multiset ℕ) : ℤ :=
  (-1 : ℤ)^(Fintype.card V - p.card) * ((cutShapes G).count p : ℤ)


theorem chromaticEval_signedPowerCoeff {K R : Type*} [Fintype K] [CommRing R]
    [Fintype G.edgeSet] (hG : G.IsTree) (x : K → R) :
    chromaticEval G x =
      ∑ p ∈ (cutShapes G).toFinset, (signedPowerCoeff G p : R) *
        (p.map (fun n => ∑ k, x k ^ n)).prod := by
  classical
  let E := G.edgeFinset
  let pwr := fun (p : Multiset ℕ) => (p.map (fun n => ∑ k, x k ^ n)).prod
  let shape := fun D : Finset (Sym2 V) => componentSizes (G.deleteEdges (↑D))
  calc
    _ = ∑ F ∈ E.powerset, (-1 : R)^F.card * pwr (componentSizes (fromEdgeSet (F : Set (Sym2 V)))) :=
      chromaticEval_power_sums G x
    _ = ∑ D ∈ E.powerset, (-1 : R)^(Fintype.card V - (shape D).card) * pwr (shape D) := by
      apply sum_bij (fun F _ => E \ F)
      · intro F _
        exact mem_powerset.mpr sdiff_subset
      · intro F hF F' hF' he
        simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF),
          Finset.sdiff_sdiff_eq_self (mem_powerset.mp hF')] using congrArg (fun a => E \ a) he
      · intro D hD
        exact ⟨E \ D, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hD)⟩
      · intro F hF
        have hsub := mem_powerset.mp hF
        have hc := componentSizes_card_delete hG (E \ F) sdiff_subset
        change (shape (E \ F)).card = _ at hc
        have hn := hG.card_edgeFinset
        change E.card + 1 = _ at hn
        rw [card_sdiff_of_subset hsub] at hc
        have hle := card_le_card hsub
        have hexp : Fintype.card V - (shape (E \ F)).card = F.card := by omega
        rw [hexp]
        simp only [shape, E, delete_complement_eq_retained F hsub]
    _ = ((cutShapes G).map (fun p => (-1 : R)^(Fintype.card V - p.card) * pwr p)).sum := by
      simp only [cutShapes, sum_eq_multiset_sum, Multiset.map_map]
      rfl
    _ = _ := by
      rw [sum_multiset_map_count]
      apply sum_congr rfl
      intro p _
      simp [signedPowerCoeff, pwr, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]


theorem cutShapes_eq_of_signedPowerCoeff_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : ∀ p, signedPowerCoeff G p = signedPowerCoeff H p) : cutShapes G = cutShapes H := by
  classical
  apply Multiset.ext.mpr
  intro p
  simpa [signedPowerCoeff, Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (h p)

private theorem order_eq_of_cutShapes_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (h : cutShapes G = cutShapes H) :
    Fintype.card V = Fintype.card W := by
  have hp : componentSizes (G.deleteEdges (↑(∅ : Finset (Sym2 V)))) ∈ cutShapes G :=
    Multiset.mem_map.mpr ⟨∅, empty_mem_powerset G.edgeFinset, rfl⟩
  exact (order_of_shape hp).symm.trans (order_of_shape (h ▸ hp))


theorem order_eq_of_signedPowerCoeff_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (h : ∀ p, signedPowerCoeff G p = signedPowerCoeff H p) :
    Fintype.card V = Fintype.card W :=
  order_eq_of_cutShapes_eq (cutShapes_eq_of_signedPowerCoeff_eq h)


theorem cutPartitions_eq_of_signedPowerCoeff_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hG : G.IsTree) (hH : H.IsTree)
    (h : ∀ p, signedPowerCoeff G p = signedPowerCoeff H p) (k : ℕ) :
    cutPartitions G k = cutPartitions H k := by
  rw [cutPartitions_from_shapes hG, cutPartitions_from_shapes hH, cutShapes_eq_of_signedPowerCoeff_eq h]


theorem distanceCount_eq_of_signedPowerCoeff_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hG : G.IsTree) (hH : H.IsTree)
    (h : ∀ p, signedPowerCoeff G p = signedPowerCoeff H p) (d : ℕ) :
    distanceCount G d = distanceCount H d := by
  exact distanceCount_eq_of_cutPartitions_eq hG hH
    (order_eq_of_signedPowerCoeff_eq h) (cutPartitions_eq_of_signedPowerCoeff_eq hG hH h) d


theorem diam_eq_of_signedPowerCoeff_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hG : G.IsTree) (hH : H.IsTree)
    (h : ∀ p, signedPowerCoeff G p = signedPowerCoeff H p) : G.diam = H.diam := by
  exact diam_eq_of_cutPartitions_eq hG hH
    (order_eq_of_signedPowerCoeff_eq h) (cutPartitions_eq_of_signedPowerCoeff_eq hG hH h)


abbrev csfInPowerSums (G : SimpleGraph V) [Fintype G.edgeSet] : MvPolynomial ℕ ℤ :=
  ∑ p ∈ (cutShapes G).toFinset, MvPolynomial.monomial (Multiset.toFinsupp p) (signedPowerCoeff G p)

theorem coeff_csfInPowerSums [Fintype G.edgeSet] (p : Multiset ℕ) :
    DiameterSix.Graph.powerCoeff (Multiset.toFinsupp p) (csfInPowerSums G) = signedPowerCoeff G p := by
  classical
  by_cases hp : p ∈ cutShapes G
  · simp [powerCoeff, csfInPowerSums, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hp]
  · simp [powerCoeff, csfInPowerSums, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      hp, signedPowerCoeff, Multiset.count_eq_zero_of_notMem hp]


theorem chromaticEval_eq_eval_csfInPowerSums {K R : Type*} [Fintype K] [CommRing R]
    [Fintype G.edgeSet] (hG : G.IsTree) (x : K → R) :
    chromaticEval G x =
    MvPolynomial.eval₂ (Int.castRingHom R) (fun n => ∑ k, x k ^ n) (csfInPowerSums G) := by
  classical
  rw [chromaticEval_signedPowerCoeff hG, csfInPowerSums, MvPolynomial.eval₂_sum]
  apply sum_congr rfl
  intro p _
  rw [MvPolynomial.eval₂_monomial, prod_multiset_map_count]
  rfl


theorem diam_eq_of_csfInPowerSums_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (hG : G.IsTree) (hH : H.IsTree)
    (h : csfInPowerSums G = csfInPowerSums H) : G.diam = H.diam := by
  apply diam_eq_of_signedPowerCoeff_eq hG hH
  intro p
  simpa only [coeff_csfInPowerSums] using congrArg (DiameterSix.Graph.powerCoeff (Multiset.toFinsupp p)) h

end DiameterSix.Graph
end
end
end
