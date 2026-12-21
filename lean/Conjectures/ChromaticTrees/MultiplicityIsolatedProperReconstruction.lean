import Mathlib
import Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine

noncomputable section
namespace MultiIsoProper
open Finset SimpleGraph
open scoped Classical

def leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card

def IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1

def coreVerts {n : ℕ} (T : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => 2 ≤ T.degree v

def leafVerts {n : ℕ} (T : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => T.degree v = 1

def coreDeg {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card

def weight {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  1 + leafNeighborCount T v

def leafWeightMultiset {n : ℕ} (T : SimpleGraph (Fin n)) : Multiset ℕ :=
  (coreVerts T).val.map (weight T)

def subforestCount {n : ℕ} (T : SimpleGraph (Fin n)) (μ : Multiset ℕ) : ℕ :=
  (T.edgeFinset.powerset.filter fun S =>
    let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
    (Finset.univ.image H.connectedComponentMk).val.map
      (fun c => (Finset.univ.filter fun v : Fin n => H.connectedComponentMk v = c).card) = μ).card

def compSizes {n : ℕ} (H : SimpleGraph (Fin n)) : Multiset ℕ :=
  (Finset.univ.image H.connectedComponentMk).val.map
    (fun c => (Finset.univ.filter fun v : Fin n => H.connectedComponentMk v = c).card)

def leafEdges {n : ℕ} (T : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  T.edgeFinset.filter fun e => ∃ v ∈ e, T.degree v = 1

def coreEdges {n : ℕ} (T : SimpleGraph (Fin n)) : Finset (Sym2 (Fin n)) :=
  T.edgeFinset.filter fun e => ∀ v ∈ e, 2 ≤ T.degree v

def coreEdgesWith {n : ℕ} (T : SimpleGraph (Fin n)) (a b : ℕ) : Finset (Sym2 (Fin n)) :=
  (coreEdges T).filter fun e => e.map (weight T) = s(a, b)

/-! ### Part 1: Basic Tree / Core / Leaf Structure for n ≥ 3 -/

lemma degree_pos_of_tree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 2 ≤ n)
    (v : Fin n) : 1 ≤ T.degree v := by
  have hne : ∃ w : Fin n, w ≠ v := by
    by_contra h
    push_neg at h
    have hle : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [h a, h b]
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨p⟩ := hT.1.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj _ =>
    have hpos : 0 < (T.neighborFinset v).card := Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hadj⟩
    rw [← T.card_neighborFinset_eq_degree]
    exact hpos

lemma not_adj_leaves_of_tree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    {u v : Fin n} (huv : T.Adj u v) (hu : T.degree u = 1) (hv : T.degree v = 1) : False := by
  have hnu : T.neighborFinset u = {v} := by
    have hmem : v ∈ T.neighborFinset u := (T.mem_neighborFinset u v).mpr huv
    have hcard : (T.neighborFinset u).card = 1 := by rw [T.card_neighborFinset_eq_degree, hu]
    exact (Finset.card_eq_one.mp hcard).elim fun w hw => by
      rw [hw, Finset.mem_singleton] at hmem; subst hmem; exact hw
  have hnv : T.neighborFinset v = {u} := by
    have hmem : u ∈ T.neighborFinset v := (T.mem_neighborFinset v u).mpr huv.symm
    have hcard : (T.neighborFinset v).card = 1 := by rw [T.card_neighborFinset_eq_degree, hv]
    exact (Finset.card_eq_one.mp hcard).elim fun w hw => by
      rw [hw, Finset.mem_singleton] at hmem; subst hmem; exact hw
  have hne : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
    have hsub : ({u, v} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have : ({u, v} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le u {v}).trans (by simp)
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hwu, hwv⟩ := hne
  obtain ⟨p⟩ := hT.1.preconnected u w
  have hmem_uv : ∀ x ∈ p.support, x = u ∨ x = v := by
    have haux : ∀ {a b : Fin n} (q : T.Walk a b), (a = u ∨ a = v) → ∀ x ∈ q.support, x = u ∨ x = v := by
      intro a b q
      induction q with
      | nil => intro ha x hx; simp at hx; rwa [hx]
      | @cons a b c hab q ih =>
        intro ha x hx
        have hb : b = u ∨ b = v := by
          rcases ha with hau | hav
          · right
            rw [hau] at hab
            have : b ∈ T.neighborFinset u := (T.mem_neighborFinset u b).mpr hab
            rw [hnu, Finset.mem_singleton] at this; exact this
          · left
            rw [hav] at hab
            have : b ∈ T.neighborFinset v := (T.mem_neighborFinset v b).mpr hab
            rw [hnv, Finset.mem_singleton] at this; exact this
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact ih hb x hx
    exact haux p (Or.inl rfl)
  rcases hmem_uv w p.end_mem_support with rfl | rfl
  · exact hwu rfl
  · exact hwv rfl

lemma leaf_unique_neighbor {n : ℕ} {T : SimpleGraph (Fin n)}
    {x : Fin n} (hx : T.degree x = 1) :
    ∃! p : Fin n, T.Adj x p := by
  have hcard : (T.neighborFinset x).card = 1 := by rw [T.card_neighborFinset_eq_degree, hx]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  refine ⟨p, (T.mem_neighborFinset x p).mp (by rw [hp]; simp), fun q hq => ?_⟩
  have := (T.mem_neighborFinset x q).mpr hq
  rw [hp, Finset.mem_singleton] at this
  exact this

def leafParent {n : ℕ} (T : SimpleGraph (Fin n)) (x : Fin n) : Fin n :=
  if h : ∃ p : Fin n, T.Adj x p then Classical.choose h else x

lemma leafParent_adj {n : ℕ} {T : SimpleGraph (Fin n)}
    {x : Fin n} (hx : T.degree x = 1) : T.Adj x (leafParent T x) := by
  obtain ⟨p, hp, _⟩ := leaf_unique_neighbor hx
  have hex : ∃ q : Fin n, T.Adj x q := ⟨p, hp⟩
  unfold leafParent
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma leafParent_eq_of_adj {n : ℕ} {T : SimpleGraph (Fin n)}
    {x p : Fin n} (hx : T.degree x = 1) (hxp : T.Adj x p) : leafParent T x = p := by
  obtain ⟨q, _, huniq⟩ := leaf_unique_neighbor hx
  exact (huniq _ (leafParent_adj hx)).trans (huniq _ hxp).symm

lemma leafParent_mem_core {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    {x : Fin n} (hx : T.degree x = 1) : leafParent T x ∈ coreVerts T := by
  have hadj := leafParent_adj hx
  have hpos := degree_pos_of_tree hT (by omega) (leafParent T x)
  have hne1 : T.degree (leafParent T x) ≠ 1 := fun h1 => not_adj_leaves_of_tree hT hn hadj hx h1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

def coreOf {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : Fin n :=
  if 2 ≤ T.degree v then v else leafParent T v

lemma coreOf_of_core {n : ℕ} {T : SimpleGraph (Fin n)} {v : Fin n} (hv : v ∈ coreVerts T) :
    coreOf T v = v := by
  unfold coreOf
  rw [if_pos (Finset.mem_filter.mp hv).2]

lemma coreOf_of_leaf {n : ℕ} {T : SimpleGraph (Fin n)} {x : Fin n} (hx : T.degree x = 1) :
    coreOf T x = leafParent T x := by
  unfold coreOf
  rw [if_neg (by omega)]

lemma coreOf_mem_core {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    (v : Fin n) : coreOf T v ∈ coreVerts T := by
  by_cases hv : 2 ≤ T.degree v
  · rw [coreOf, if_pos hv]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · have hpos := degree_pos_of_tree hT (by omega) v
    have hx : T.degree v = 1 := by omega
    rw [coreOf_of_leaf hx]
    exact leafParent_mem_core hT hn hx

lemma coreVerts_disjoint_leafVerts {n : ℕ} (T : SimpleGraph (Fin n)) :
    Disjoint (coreVerts T) (leafVerts T) := by
  rw [Finset.disjoint_left]
  intro v hc hl
  have h1 := (Finset.mem_filter.mp hc).2
  have h2 := (Finset.mem_filter.mp hl).2
  omega

lemma coreVerts_union_leafVerts {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n) :
    coreVerts T ∪ leafVerts T = Finset.univ := by
  ext v
  simp only [Finset.mem_union, coreVerts, leafVerts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hpos := degree_pos_of_tree hT (by omega) v
  omega

lemma card_core_add_leaf {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n) :
    (coreVerts T).card + (leafVerts T).card = n := by
  rw [← Finset.card_union_of_disjoint (coreVerts_disjoint_leafVerts T),
    coreVerts_union_leafVerts hT hn, Finset.card_univ, Fintype.card_fin]

lemma card_fiber_coreOf {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    {v : Fin n} (hv : v ∈ coreVerts T) :
    (Finset.univ.filter fun x : Fin n => coreOf T x = v).card = weight T v := by
  have hset : (Finset.univ.filter fun x : Fin n => coreOf T x = v) =
      insert v (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hcx
      by_cases hx : 2 ≤ T.degree x
      · left; rw [coreOf, if_pos hx] at hcx; exact hcx
      · right
        have hpos := degree_pos_of_tree hT (by omega) x
        have hx1 : T.degree x = 1 := by omega
        rw [coreOf_of_leaf hx1] at hcx
        refine ⟨?_, hx1⟩
        rw [← hcx]
        exact (leafParent_adj hx1).symm
    · rintro (rfl | ⟨hadj, hx1⟩)
      · exact coreOf_of_core hv
      · rw [coreOf_of_leaf hx1]
        exact leafParent_eq_of_adj hx1 hadj.symm
  have hv_not : v ∉ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1) := by
    intro hmem
    exact T.loopless.irrefl v (Finset.mem_filter.mp hmem).2.1
  rw [hset, Finset.card_insert_of_notMem hv_not]
  unfold weight leafNeighborCount
  omega

lemma weight_ge_two {n : ℕ} {T : SimpleGraph (Fin n)} (hProp : IsProperTree T)
    {v : Fin n} (hv : v ∈ coreVerts T) : 2 ≤ weight T v := by
  have h2 : 2 ≤ T.degree v := (Finset.mem_filter.mp hv).2
  rcases hProp v with h1 | ⟨u, hadj, hu1⟩
  · omega
  · have hpos : 0 < leafNeighborCount T v :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hu1⟩⟩
    unfold weight
    omega

lemma card_leafEdges {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n) :
    (leafEdges T).card = (leafVerts T).card := by
  symm
  refine Finset.card_bij (fun x _ => s(x, leafParent T x)) ?_ ?_ ?_
  · intro x hx
    have hx1 : T.degree x = 1 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr (leafParent_adj hx1), x, by simp, hx1⟩
  · intro x hx y hy heq
    have hx1 : T.degree x = 1 := (Finset.mem_filter.mp hx).2
    have hy1 : T.degree y = 1 := (Finset.mem_filter.mp hy).2
    have hpx : 2 ≤ T.degree (leafParent T x) := (Finset.mem_filter.mp (leafParent_mem_core hT hn hx1)).2
    have hpy : 2 ≤ T.degree (leafParent T y) := (Finset.mem_filter.mp (leafParent_mem_core hT hn hy1)).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨hxy, _⟩
    · rfl
    · exfalso; rw [hxy] at hx1; omega
  · intro e he
    obtain ⟨heT, x, hxe, hx1⟩ := Finset.mem_filter.mp he
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, ?_⟩
    rcases e with ⟨a, b⟩
    have hab : T.Adj a b := T.mem_edgeFinset.mp heT
    simp only [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · rw [leafParent_eq_of_adj hx1 hab]
    · rw [leafParent_eq_of_adj hx1 hab.symm, Sym2.eq_swap]

/-! ### Part 2: Euler Formula for Subforests and Exact Subforest-to-Core-Edge Bijection -/

lemma isCycle_cons_of_isPath {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : G.Adj u v) (p : G.Walk v u) (hp : p.IsPath) (hne : s(u, v) ∉ p.edges) :
    (SimpleGraph.Walk.cons huv p).IsCycle := by
  refine ⟨⟨⟨?_⟩, by intro h; cases h⟩, ?_⟩
  · simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    exact ⟨hne, hp.edges_nodup⟩
  · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
    exact hp.support_nodup

lemma card_components_add_card_edges {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    {S : Finset (Sym2 (Fin n))} (hST : S ⊆ T.edgeFinset) :
    (Finset.univ.image (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).connectedComponentMk).card +
      S.card = n := by
  induction S using Finset.induction_on with
  | empty =>
    have hbot : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) = ⊥ := by
      ext u v; simp
    rw [hbot, Finset.card_empty, add_zero]
    have hinj : Function.Injective (⊥ : SimpleGraph (Fin n)).connectedComponentMk := by
      intro u v h
      have hr : (⊥ : SimpleGraph (Fin n)).Reachable u v := SimpleGraph.ConnectedComponent.exact h
      obtain ⟨p⟩ := hr
      cases p with
      | nil => rfl
      | cons hadj _ => exact hadj.elim
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  | @insert e S heS ih =>
    have hST' : S ⊆ T.edgeFinset := (Finset.subset_insert e S).trans hST
    have heT : e ∈ T.edgeFinset := hST (Finset.mem_insert_self e S)
    rcases e with ⟨u, v⟩
    have huv_T : T.Adj u v := T.mem_edgeFinset.mp heT
    have huv_ne : u ≠ v := huv_T.ne
    let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
    let H' := SimpleGraph.fromEdgeSet ((insert s(u, v) S : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    have hHS : H ≤ T := by
      intro a b hab
      rw [SimpleGraph.fromEdgeSet_adj] at hab
      exact T.mem_edgeFinset.mp (hST' hab.1)
    -- u and v are NOT reachable in H (since T is acyclic and s(u, v) ∉ S)
    have hnot_reach : ¬ H.Reachable u v := by
      intro hr
      obtain ⟨p⟩ := hr
      let pT : T.Walk u v := p.mapLe hHS
      have hne_edge : s(u, v) ∉ pT.edges := by
        intro hmem
        have : s(u, v) ∈ p.edges := by simpa [pT] using hmem
        obtain ⟨a, b, hab, hsym⟩ : ∃ a b, H.Adj a b ∧ s(a, b) = s(u, v) := by
          have hsub := SimpleGraph.Walk.edges_subset_edgeSet p this
          exact ⟨u, v, hsub, rfl⟩
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rw [hsym] at hab
        exact heS hab.1
      have hne_path : s(u, v) ∉ pT.toPath.val.edges := fun h => hne_edge (SimpleGraph.Walk.edges_toPath_subset_edges pT h)
      let cyc : T.Walk u u := SimpleGraph.Walk.cons huv_T pT.toPath.val.reverse
      have hcyc : cyc.IsCycle :=
        isCycle_cons_of_isPath huv_T pT.toPath.val.reverse pT.toPath.prop.reverse
          (by simpa [Sym2.eq_swap] using hne_path)
      exact hT.isAcyclic cyc hcyc
    -- Relation between H'.Reachable and H.Reachable
    have hreach_iff : ∀ x y : Fin n, H'.Reachable x y ↔
        H.Reachable x y ∨ (H.Reachable x u ∧ H.Reachable v y) ∨ (H.Reachable x v ∧ H.Reachable u y) := by
      intro x y
      constructor
      · intro ⟨q⟩
        induction q with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons a b c hab q ihq =>
          have hab' : H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
            rw [SimpleGraph.fromEdgeSet_adj] at hab
            rcases Finset.mem_insert.mp hab.1 with hEq | hS
            · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inl ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨hS, hab.2⟩)
          rcases hab' with hH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ihq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (hH.reachable.trans h)
            · exact Or.inr (Or.inl ⟨hH.reachable.trans h1, h2⟩)
            · exact Or.inr (Or.inr ⟨hH.reachable.trans h1, h2⟩)
          · rcases ihq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact (hnot_reach h1.symm).elim
            · exact Or.inl h2
          · rcases ihq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
            · exact Or.inl h2
            · exact (hnot_reach h1).elim
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h.mono (SimpleGraph.fromEdgeSet_mono (Finset.subset_insert _ _))
        · have huv' : H'.Adj u v := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_insert_self _ _, huv_ne⟩
          exact ((h1.mono (SimpleGraph.fromEdgeSet_mono (Finset.subset_insert _ _))).trans
            huv'.reachable).trans (h2.mono (SimpleGraph.fromEdgeSet_mono (Finset.subset_insert _ _)))
        · have hvu' : H'.Adj v u := (SimpleGraph.fromEdgeSet_adj _).mpr
            ⟨by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _, huv_ne.symm⟩
          exact ((h1.mono (SimpleGraph.fromEdgeSet_mono (Finset.subset_insert _ _))).trans
            hvu'.reachable).trans (h2.mono (SimpleGraph.fromEdgeSet_mono (Finset.subset_insert _ _)))
    -- Therefore num_components(H') + 1 = num_components(H)
    have hcomp_card :
        (Finset.univ.image H'.connectedComponentMk).card + 1 =
        (Finset.univ.image H.connectedComponentMk).card := by
      let cu := H.connectedComponentMk u
      let cv := H.connectedComponentMk v
      have hcuv_ne : cu ≠ cv := fun h => hnot_reach (SimpleGraph.ConnectedComponent.exact h)
      let f : H.ConnectedComponent → H'.ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (SimpleGraph.fromEdgeSet_mono (Finset.subset_insert _ _)))
      have hf_eq : ∀ x : Fin n, f (H.connectedComponentMk x) = H'.connectedComponentMk x := fun _ => rfl
      have hf_im : ((Finset.univ.image H.connectedComponentMk).erase cv).image f =
          Finset.univ.image H'.connectedComponentMk := by
        ext c
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c0, ⟨_, x, rfl⟩, rfl⟩
          exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩
          by_cases hx : H.connectedComponentMk x = cv
          · refine ⟨cu, ⟨hcuv_ne, u, rfl⟩, ?_⟩
            rw [hf_eq]
            apply SimpleGraph.ConnectedComponent.eq.mpr
            have hxv : H.Reachable x v := SimpleGraph.ConnectedComponent.exact hx
            exact (hreach_iff u x).mpr (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hxv.symm⟩))
          · exact ⟨H.connectedComponentMk x, ⟨hx, x, rfl⟩, rfl⟩
      have hf_inj : Set.InjOn f (((Finset.univ.image H.connectedComponentMk).erase cv : Finset _) : Set _) := by
        rintro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hc₁ hc₂
        obtain ⟨hne1, x₁, rfl⟩ := hc₁
        obtain ⟨hne2, x₂, rfl⟩ := hc₂
        have hr := (hreach_iff x₁ x₂).mp (SimpleGraph.ConnectedComponent.exact heq)
        rcases hr with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact SimpleGraph.ConnectedComponent.eq.mpr h
        · exfalso; exact hne2 (SimpleGraph.ConnectedComponent.eq.mpr h2.symm)
        · exfalso; exact hne1 (SimpleGraph.ConnectedComponent.eq.mpr h1)
      rw [← hf_im, Finset.card_image_of_injOn hf_inj,
        Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))]
      have hpos : 1 ≤ (Finset.univ.image H.connectedComponentMk).card :=
        Finset.card_pos.mpr ⟨cv, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
      omega
    change (Finset.univ.image H'.connectedComponentMk).card + (insert s(u, v) S).card = n
    rw [Finset.card_insert_of_notMem heS]
    have hih : (Finset.univ.image H.connectedComponentMk).card + S.card = n := ih hST'
    omega

lemma multiset_erase_two_add {M : Multiset ℕ} {a b : ℕ}
    (hab : ({a, b} : Multiset ℕ) ≤ M) :
    (M.erase a).erase b + {a, b} = M := by
  have haM : a ∈ M := Multiset.mem_of_le hab (by simp)
  have hbM : b ∈ M.erase a := by
    have hc := Multiset.le_iff_count.mp hab b
    by_cases hba : b = a
    · subst hba
      have h2 : ({b, b} : Multiset ℕ).count b = 2 := by simp
      have hce : (M.erase b).count b = M.count b - 1 := Multiset.count_erase_self b M
      exact Multiset.count_pos.mp (by omega)
    · have h1' : ({a, b} : Multiset ℕ).count b = 1 := by simp [hba]
      have hce : (M.erase a).count b = M.count b := Multiset.count_erase_of_ne hba M
      exact Multiset.count_pos.mp (by omega)
  have h1 : b ::ₘ (M.erase a).erase b = M.erase a := Multiset.cons_erase hbM
  have h2 : a ::ₘ M.erase a = M := Multiset.cons_erase haM
  calc
    (M.erase a).erase b + {a, b}
      = a ::ₘ (b ::ₘ (M.erase a).erase b) := by
        rw [← Multiset.singleton_add, ← Multiset.singleton_add]
        have hpair : ({a, b} : Multiset ℕ) = {a} + {b} := rfl
        rw [hpair]; abel
    _ = a ::ₘ M.erase a := by rw [h1]
    _ = M := h2

lemma multiset_recover_pair {M : Multiset ℕ} {a b x y : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hab : ({a, b} : Multiset ℕ) ≤ M) (hxy : ({x, y} : Multiset ℕ) ≤ M)
    (heq : (M.erase a).erase b + {a + b} = (M.erase x).erase y + {x + y}) :
    s(x, y) = s(a, b) := by
  have h1 := multiset_erase_two_add hab
  have h2 := multiset_erase_two_add hxy
  have h3 : M + ({a + b} + {x, y}) = M + ({x + y} + {a, b}) := by
    calc
      M + ({a + b} + {x, y})
        = ((M.erase a).erase b + {a, b}) + ({a + b} + {x, y}) := by rw [h1]
      _ = ((M.erase a).erase b + {a + b}) + ({a, b} + {x, y}) := by abel
      _ = ((M.erase x).erase y + {x + y}) + ({a, b} + {x, y}) := by rw [heq]
      _ = ((M.erase x).erase y + {x, y}) + ({x + y} + {a, b}) := by abel
      _ = M + ({x + y} + {a, b}) := by rw [h2]
  have h4 : ({a + b} + {x, y} : Multiset ℕ) = {x + y} + {a, b} := add_left_cancel h3
  have hmem : a + b ∈ ({x + y} + {a, b} : Multiset ℕ) := by
    rw [← h4]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hmem
  have hsum : a + b = x + y := by
    rcases hmem with h | h
    · exact h
    · rcases Multiset.mem_cons.mp h with h1 | h2
      · omega
      · have := Multiset.mem_singleton.mp h2; omega
  rw [hsum] at h4
  have hpair : ({x, y} : Multiset ℕ) = {a, b} := add_left_cancel h4
  have hx_mem : x ∈ ({a, b} : Multiset ℕ) := by
    rw [← hpair]; exact Multiset.mem_cons_self x {y}
  rcases Multiset.mem_cons.mp hx_mem with rfl | hxb
  · have hyb : y = b := by omega
    subst hyb; rfl
  · have hxa : x = b := Multiset.mem_singleton.mp hxb
    subst hxa
    have hya : y = a := by omega
    subst hya; exact Sym2.eq_swap

lemma compSizes_insert_coreEdge {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    {u v : Fin n} (hu : u ∈ coreVerts T) (hv : v ∈ coreVerts T) (huv : T.Adj u v) :
    compSizes (SimpleGraph.fromEdgeSet ((insert s(u, v) (leafEdges T) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))) =
      ((leafWeightMultiset T).erase (weight T u)).erase (weight T v) + {weight T u + weight T v} := by
  let H := SimpleGraph.fromEdgeSet ((insert s(u, v) (leafEdges T) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have huv_ne : u ≠ v := huv.ne
  -- Characterize H.Reachable
  have hreach_leaf : ∀ x : Fin n, H.Reachable x (coreOf T x) := by
    intro x
    by_cases hx : 2 ≤ T.degree x
    · rw [coreOf, if_pos hx]
    · have hpos := degree_pos_of_tree hT (by omega) x
      have hx1 : T.degree x = 1 := by omega
      rw [coreOf_of_leaf hx1]
      have hadj : H.Adj x (leafParent T x) := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨Finset.mem_insert_of_mem ?_, (leafParent_adj hx1).ne⟩
        exact Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr (leafParent_adj hx1), x, by simp, hx1⟩
      exact hadj.reachable
  have huv_H : H.Adj u v := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_insert_self _ _, huv_ne⟩
  have hreach_iff : ∀ x y : Fin n, H.Reachable x y ↔
      coreOf T x = coreOf T y ∨
      (coreOf T x = u ∧ coreOf T y = v) ∨ (coreOf T x = v ∧ coreOf T y = u) := by
    intro x y
    constructor
    · intro ⟨q⟩
      induction q with
      | nil => exact Or.inl rfl
      | @cons a b c hab q ih =>
        have hstep : coreOf T a = coreOf T b ∨
            (coreOf T a = u ∧ coreOf T b = v) ∨ (coreOf T a = v ∧ coreOf T b = u) := by
          rw [SimpleGraph.fromEdgeSet_adj] at hab
          rcases Finset.mem_insert.mp hab.1 with hEq | hL
          · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [coreOf_of_core hu, coreOf_of_core hv]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · rw [coreOf_of_core hu, coreOf_of_core hv]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · obtain ⟨heT, w, hw, hw1⟩ := Finset.mem_filter.mp hL
            have habT : T.Adj a b := T.mem_edgeFinset.mp heT
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · left
              have hb_c := leafParent_mem_core hT hn hw1
              rw [coreOf_of_leaf hw1, leafParent_eq_of_adj hw1 habT,
                coreOf_of_core (leafParent_eq_of_adj hw1 habT ▸ hb_c)]
            · left
              have ha_c := leafParent_mem_core hT hn hw1
              rw [coreOf_of_leaf hw1, leafParent_eq_of_adj hw1 habT.symm,
                coreOf_of_core (leafParent_eq_of_adj hw1 habT.symm ▸ ha_c)]
        rcases hstep with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1]
        · rcases ih with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inr (Or.inl ⟨h1, h3 ▸ h2⟩)
          · exfalso; exact huv_ne (h3.symm.trans h2)
          · exact Or.inl (h1.trans h4.symm)
        · rcases ih with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inr (Or.inr ⟨h1, h3 ▸ h2⟩)
          · exact Or.inl (h1.trans h4.symm)
          · exfalso; exact huv_ne (h2.symm.trans h3)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact (hreach_leaf x).trans (h ▸ (hreach_leaf y).symm)
      · exact ((hreach_leaf x).trans (h1 ▸ huv_H.reachable)).trans (h2 ▸ (hreach_leaf y).symm)
      · exact ((hreach_leaf x).trans (h1 ▸ huv_H.symm.reachable)).trans (h2 ▸ (hreach_leaf y).symm)
  -- Express Finset.univ.image H.connectedComponentMk as insert (mk u) (((coreVerts T).erase u).erase v).image mk
  let rest := ((coreVerts T).erase u).erase v
  have hcomp_eq : Finset.univ.image H.connectedComponentMk =
      insert (H.connectedComponentMk u) (rest.image H.connectedComponentMk) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, rest, Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hxu : coreOf T x = u ∨ coreOf T x = v
      · left
        apply SimpleGraph.ConnectedComponent.eq.mpr
        rcases hxu with h | h
        · exact (hreach_iff x u).mpr (Or.inl (h.trans (coreOf_of_core hu).symm))
        · exact (hreach_iff x u).mpr (Or.inr (Or.inr ⟨h, coreOf_of_core hu⟩))
      · push_neg at hxu
        right
        refine ⟨coreOf T x, ⟨hxu.2, hxu.1, coreOf_mem_core hT hn x⟩, ?_⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr (hreach_leaf x)).symm
    · rintro (rfl | ⟨w, _, rfl⟩)
      · exact ⟨u, rfl⟩
      · exact ⟨w, rfl⟩
  have hu_not_rest : H.connectedComponentMk u ∉ rest.image H.connectedComponentMk := by
    intro hmem
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
    simp only [rest, Finset.mem_erase] at hw
    have hr := (hreach_iff w u).mp (SimpleGraph.ConnectedComponent.exact heq)
    rw [coreOf_of_core hw.2.2, coreOf_of_core hu] at hr
    rcases hr with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact hw.2.1 h
    · exact hw.2.1 h
    · exact hw.1 h
  have hrest_inj : Set.InjOn H.connectedComponentMk (rest : Set (Fin n)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_coe, rest, Finset.mem_erase] at hw₁ hw₂
    have hr := (hreach_iff w₁ w₂).mp (SimpleGraph.ConnectedComponent.exact heq)
    rw [coreOf_of_core hw₁.2.2, coreOf_of_core hw₂.2.2] at hr
    rcases hr with h | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact (hw₁.2.1 h).elim
    · exact (hw₁.1 h).elim
  -- Sizes of components
  have hsize_u : (Finset.univ.filter fun x : Fin n => H.connectedComponentMk x = H.connectedComponentMk u).card =
      weight T u + weight T v := by
    have hset : (Finset.univ.filter fun x : Fin n => H.connectedComponentMk x = H.connectedComponentMk u) =
        (Finset.univ.filter fun x : Fin n => coreOf T x = u) ∪
        (Finset.univ.filter fun x : Fin n => coreOf T x = v) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [SimpleGraph.ConnectedComponent.eq, hreach_iff, coreOf_of_core hu]
      constructor
      · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
        · exact Or.inl h
        · exact (huv_ne h).elim
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨h, rfl⟩)
    have hdisj : Disjoint (Finset.univ.filter fun x : Fin n => coreOf T x = u)
        (Finset.univ.filter fun x : Fin n => coreOf T x = v) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact huv_ne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    rw [hset, Finset.card_union_of_disjoint hdisj, card_fiber_coreOf hT hn hu, card_fiber_coreOf hT hn hv]
  have hsize_w : ∀ w ∈ rest,
      (Finset.univ.filter fun x : Fin n => H.connectedComponentMk x = H.connectedComponentMk w).card =
      weight T w := by
    intro w hw
    simp only [rest, Finset.mem_erase] at hw
    have hset : (Finset.univ.filter fun x : Fin n => H.connectedComponentMk x = H.connectedComponentMk w) =
        (Finset.univ.filter fun x : Fin n => coreOf T x = w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [SimpleGraph.ConnectedComponent.eq, hreach_iff, coreOf_of_core hw.2.2]
      constructor
      · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
        · exact h
        · exact (hw.1 h).elim
        · exact (hw.2.1 h).elim
      · exact Or.inl
    rw [hset, card_fiber_coreOf hT hn hw.2.2]
  -- Assemble compSizes
  unfold compSizes
  rw [hcomp_eq, Finset.insert_val_of_notMem hu_not_rest, Multiset.map_cons, hsize_u,
    Finset.image_val_of_injOn hrest_inj, Multiset.map_map]
  have hmap_eq : rest.val.map ((fun c => (Finset.univ.filter fun x : Fin n =>
      H.connectedComponentMk x = c).card) ∘ H.connectedComponentMk) = rest.val.map (weight T) := by
    refine Multiset.map_congr rfl fun w hw => hsize_w w hw
  rw [hmap_eq]
  have hrest_map : rest.val.map (weight T) =
      ((leafWeightMultiset T).erase (weight T u)).erase (weight T v) := by
    unfold leafWeightMultiset rest
    rw [Finset.erase_val, Finset.erase_val]
    have hu_in : u ∈ (coreVerts T).val := hu
    have hv_in : v ∈ (coreVerts T).val.erase u :=
      (Multiset.mem_erase_of_ne huv_ne.symm).mpr hv
    have h1 : ((coreVerts T).val.erase u).map (weight T) =
        ((coreVerts T).val.map (weight T)).erase (weight T u) := by
      have hc := Multiset.cons_erase hu_in
      have hm := congrArg (Multiset.map (weight T)) hc
      rw [Multiset.map_cons] at hm
      have hw_mem : weight T u ∈ (coreVerts T).val.map (weight T) := Multiset.mem_map_of_mem _ hu_in
      have hc2 := Multiset.cons_erase hw_mem
      exact (Multiset.cons_inj_right (weight T u)).mp (hm.trans hc2.symm)
    have h2 : (((coreVerts T).val.erase u).erase v).map (weight T) =
        (((coreVerts T).val.erase u).map (weight T)).erase (weight T v) := by
      have hc := Multiset.cons_erase hv_in
      have hm := congrArg (Multiset.map (weight T)) hc
      rw [Multiset.map_cons] at hm
      have hw_mem : weight T v ∈ ((coreVerts T).val.erase u).map (weight T) :=
        Multiset.mem_map_of_mem _ hv_in
      have hc2 := Multiset.cons_erase hw_mem
      exact (Multiset.cons_inj_right (weight T v)).mp (hm.trans hc2.symm)
    rw [h2, h1]
  rw [hrest_map, ← Multiset.singleton_add, add_comm]

lemma card_coreEdgesWith_eq_subforestCount {n : ℕ} {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hProp : IsProperTree T) (hn : 3 ≤ n) {a b : ℕ}
    (hab : ({a, b} : Multiset ℕ) ≤ leafWeightMultiset T) :
    (coreEdgesWith T a b).card =
      subforestCount T (((leafWeightMultiset T).erase a).erase b + {a + b}) := by
  let M := leafWeightMultiset T
  let μ := (M.erase a).erase b + {a + b}
  have haM : a ∈ M := Multiset.mem_of_le hab (by simp)
  have hbM : b ∈ M := Multiset.mem_of_le hab (by simp)
  have ha2 : 2 ≤ a := by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp haM
    exact weight_ge_two hProp hv
  have hb2 : 2 ≤ b := by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hbM
    exact weight_ge_two hProp hv
  have h1not : 1 ∉ μ := by
    intro h1
    simp only [μ, Multiset.mem_add, Multiset.mem_singleton] at h1
    rcases h1 with h | h
    · have hm : 1 ∈ M := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase h)
      obtain ⟨v, hv, hv1⟩ := Multiset.mem_map.mp hm
      have := weight_ge_two hProp hv
      omega
    · omega
  have hμ_card : μ.card + 1 = (coreVerts T).card := by
    have hM_card : M.card = (coreVerts T).card := by simp [M, leafWeightMultiset]
    have hadd : (M.erase a).erase b + {a, b} = M := multiset_erase_two_add hab
    have hcard_add := congrArg Multiset.card hadd
    have hpair_card : ({a, b} : Multiset ℕ).card = 2 := by simp
    rw [Multiset.card_add, hpair_card] at hcard_add
    simp only [μ, Multiset.card_add, Multiset.card_singleton]
    omega
  unfold subforestCount
  simp only [bind_pure_comp, Finset.fmap_def]
  rw [Finset.filter_image]
  refine Eq.trans ?_ (Finset.card_image_of_injective _ Finset.coe_injective).symm
  refine Finset.card_bij
    (s := coreEdgesWith T a b)
    (t := T.edgeFinset.powerset.filter fun S : Finset (Sym2 (Fin n)) =>
      let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
      (Finset.univ.image H.connectedComponentMk).val.map
        (fun c => (Finset.univ.filter fun v : Fin n => H.connectedComponentMk v = c).card) = μ)
    (fun e _ => insert e (leafEdges T)) ?_ ?_ ?_
  · intro e he
    obtain ⟨heC, hmap⟩ := Finset.mem_filter.mp he
    obtain ⟨heT, hdeg⟩ := Finset.mem_filter.mp heC
    rcases e with ⟨u, v⟩
    have hu : u ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg u (by simp)⟩
    have hv : v ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg v (by simp)⟩
    have huv : T.Adj u v := T.mem_edgeFinset.mp heT
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · exact Finset.insert_subset heT (Finset.filter_subset _ _)
    · change compSizes _ = μ
      rw [compSizes_insert_coreEdge hT hn hu hv huv]
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm b a]
        have he_comm : (M.erase b).erase a = (M.erase a).erase b := Multiset.erase_comm M b a
        rw [he_comm]
  · intro e₁ he₁ e₂ he₂ heq
    have hn1 : e₁ ∉ leafEdges T := by
      intro hL
      obtain ⟨_, w, hw, hw1⟩ := Finset.mem_filter.mp hL
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2 w hw
      omega
    have hn2 : e₂ ∉ leafEdges T := by
      intro hL
      obtain ⟨_, w, hw, hw1⟩ := Finset.mem_filter.mp hL
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2 w hw
      omega
    have hmem : e₁ ∈ insert e₂ (leafEdges T) := by rw [← heq]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with rfl | hL
    · rfl
    · exact (hn1 hL).elim
  · intro S hS
    obtain ⟨hSpow, hcomp⟩ := Finset.mem_filter.mp hS
    have hST : S ⊆ T.edgeFinset := Finset.mem_powerset.mp hSpow
    let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
    -- Every leaf edge must belong to S (otherwise that leaf is an isolated component of size 1)
    have hL_sub : leafEdges T ⊆ S := by
      intro e heL
      obtain ⟨heT, x, hxe, hx1⟩ := Finset.mem_filter.mp heL
      by_contra heS
      -- x has no incident edges in S
      have hiso : ∀ y : Fin n, ¬ H.Adj x y := by
        intro y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        have hxyT : T.Adj x y := T.mem_edgeFinset.mp (hST hxy.1)
        have hEq : s(x, y) = e := by
          rcases e with ⟨p, q⟩
          have hpq : T.Adj p q := T.mem_edgeFinset.mp heT
          simp only [Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · have h1 := leafParent_eq_of_adj hx1 hxyT
            have h2 := leafParent_eq_of_adj hx1 hpq
            rw [← h1, h2]
          · have h1 := leafParent_eq_of_adj hx1 hxyT
            have h2 := leafParent_eq_of_adj hx1 hpq.symm
            rw [← h1, h2, Sym2.eq_swap]
        exact heS (hEq ▸ hxy.1)
      have hcomp1 : (Finset.univ.filter fun y : Fin n => H.connectedComponentMk y = H.connectedComponentMk x).card = 1 := by
        have hset : (Finset.univ.filter fun y : Fin n => H.connectedComponentMk y = H.connectedComponentMk x) = {x} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hEq
            obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hEq.symm
            cases q with
            | nil => rfl
            | cons hadj _ => exact (hiso _ hadj).elim
          · rintro rfl; rfl
        rw [hset, Finset.card_singleton]
      have h1in : 1 ∈ compSizes H := by
        unfold compSizes
        rw [← hcomp1]
        exact Multiset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      have hcomp' : compSizes H = μ := hcomp
      rw [hcomp'] at h1in
      exact h1not h1in
    -- By Euler formula, S.card = (leafEdges T).card + 1
    have heuler : (Finset.univ.image H.connectedComponentMk).card + S.card = n :=
      card_components_add_card_edges hT hST
    have hcomp_cnt : (Finset.univ.image H.connectedComponentMk).card = μ.card := by
      have hcomp' : compSizes H = μ := hcomp
      have h := congrArg Multiset.card hcomp'
      rw [compSizes, Multiset.card_map] at h
      exact h
    have hcard_S : S.card = (leafEdges T).card + 1 := by
      have h1 := card_core_add_leaf hT hn
      have h2 := card_leafEdges hT hn
      omega
    have hsdiff_card : (S \ leafEdges T).card = 1 := by
      rw [Finset.card_sdiff_of_subset hL_sub]
      omega
    obtain ⟨e, he_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
    have he_in : e ∈ S \ leafEdges T := by rw [he_sdiff]; simp
    obtain ⟨heS, he_notL⟩ := Finset.mem_sdiff.mp he_in
    have hS_eq : S = insert e (leafEdges T) := by
      ext f
      simp only [Finset.mem_insert]
      constructor
      · intro hf
        by_cases hfL : f ∈ leafEdges T
        · exact Or.inr hfL
        · left
          have : f ∈ S \ leafEdges T := Finset.mem_sdiff.mpr ⟨hf, hfL⟩
          rw [he_sdiff, Finset.mem_singleton] at this
          exact this
      · rintro (rfl | hfL)
        · exact heS
        · exact hL_sub hfL
    have heT : e ∈ T.edgeFinset := hST heS
    have heC : e ∈ coreEdges T := by
      refine Finset.mem_filter.mpr ⟨heT, fun w hwe => ?_⟩
      have hpos := degree_pos_of_tree hT (by omega) w
      have hne1 : T.degree w ≠ 1 := fun h1 => he_notL (Finset.mem_filter.mpr ⟨heT, w, hwe, h1⟩)
      omega
    rcases e with ⟨u, v⟩
    have hu : u ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heC).2 u (by simp)⟩
    have hv : v ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heC).2 v (by simp)⟩
    have huv : T.Adj u v := T.mem_edgeFinset.mp heT
    have hcomp_uv : ((leafWeightMultiset T).erase (weight T u)).erase (weight T v) +
        {weight T u + weight T v} = μ := by
      rw [← compSizes_insert_coreEdge hT hn hu hv huv, ← hS_eq]
      exact hcomp
    have hxy_le : ({weight T u, weight T v} : Multiset ℕ) ≤ M := by
      have hpair : ({u, v} : Finset (Fin n)) ⊆ coreVerts T := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hle_val : ({u, v} : Finset (Fin n)).val ≤ (coreVerts T).val :=
        Finset.val_le_iff.mpr hpair
      have hmap_le := Multiset.map_le_map (f := weight T) hle_val
      rw [Finset.insert_val_of_notMem (by simp [huv.ne])] at hmap_le
      simpa [M, leafWeightMultiset] using hmap_le
    have hsym : s(weight T u, weight T v) = s(a, b) :=
      multiset_recover_pair ha2 hb2 (weight_ge_two hProp hu) (weight_ge_two hProp hv)
        hab hxy_le hcomp_uv.symm
    exact ⟨s(u, v), Finset.mem_filter.mpr ⟨heC, hsym⟩, hS_eq.symm⟩

lemma card_coreEdgesWith_eq {n : ℕ} {T T' : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hT' : T'.IsTree) (hProp : IsProperTree T) (hProp' : IsProperTree T')
    (hn : 3 ≤ n) (hM : leafWeightMultiset T = leafWeightMultiset T')
    (hsub : ∀ μ : Multiset ℕ, subforestCount T μ = subforestCount T' μ) (a b : ℕ) :
    (coreEdgesWith T a b).card = (coreEdgesWith T' a b).card := by
  by_cases hab : ({a, b} : Multiset ℕ) ≤ leafWeightMultiset T
  · have hab' : ({a, b} : Multiset ℕ) ≤ leafWeightMultiset T' := hM ▸ hab
    rw [card_coreEdgesWith_eq_subforestCount hT hProp hn hab,
        card_coreEdgesWith_eq_subforestCount hT' hProp' hn hab', hM, hsub]
  · have h0 : ∀ (G : SimpleGraph (Fin n)), ¬ ({a, b} : Multiset ℕ) ≤ leafWeightMultiset G →
        (coreEdgesWith G a b).card = 0 := by
      intro G hnot
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heC, hmap⟩ := Finset.mem_filter.mp he
      obtain ⟨heG, hdeg⟩ := Finset.mem_filter.mp heC
      rcases e with ⟨u, v⟩
      have huv : G.Adj u v := G.mem_edgeFinset.mp heG
      have hu : u ∈ coreVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg u (by simp)⟩
      have hv : v ∈ coreVerts G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg v (by simp)⟩
      have hpair : ({u, v} : Finset (Fin n)) ⊆ coreVerts G := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hle_val := Multiset.map_le_map (f := weight G) (Finset.val_le_iff.mpr hpair)
      rw [Finset.insert_val_of_notMem (by simp [huv.ne])] at hle_val
      have hle_uv : ({weight G u, weight G v} : Multiset ℕ) ≤ leafWeightMultiset G := by
        simpa [leafWeightMultiset] using hle_val
      rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hle_uv; exact hnot hle_uv
      · rw [h1, h2] at hle_uv
        have hcomm : ({b, a} : Multiset ℕ) = {a, b} := Multiset.pair_comm b a
        rw [hcomm] at hle_uv; exact hnot hle_uv
    rw [h0 T hab, h0 T' (hM ▸ hab)]

/-! ### Part 3: Lifting a Weight-Preserving Core Isomorphism to Full Tree Isomorphism -/

lemma iso_of_core_iso {n : ℕ} {T T' : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hT' : T'.IsTree) (hn : 3 ≤ n)
    (eCore : (coreVerts T) ≃ (coreVerts T'))
    (hAdj : ∀ u v : coreVerts T, T.Adj u.1 v.1 ↔ T'.Adj (eCore u).1 (eCore v).1)
    (hWt : ∀ u : coreVerts T, weight T u.1 = weight T' (eCore u).1) :
    Nonempty (T ≃g T') := by
  let leavesAt (G : SimpleGraph (Fin n)) (c : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n => G.Adj c x ∧ G.degree x = 1
  have hL_card : ∀ u : coreVerts T, (leavesAt T u.1).card = (leavesAt T' (eCore u).1).card := by
    intro u
    have hw := hWt u
    unfold weight leafNeighborCount at hw
    dsimp only [leavesAt]
    omega
  have hL_equiv : ∀ u : coreVerts T, Nonempty ((leavesAt T u.1) ≃ (leavesAt T' (eCore u).1)) :=
    fun u => ⟨Fintype.equivOfCardEq (by simp [hL_card u])⟩
  let eLeaf (u : coreVerts T) : (leavesAt T u.1) ≃ (leavesAt T' (eCore u).1) :=
    Classical.choice (hL_equiv u)
  -- Define forward and backward maps on Fin n
  let fwd : Fin n → Fin n := fun x =>
    if hx : x ∈ coreVerts T then (eCore ⟨x, hx⟩).1
    else
      have hx1 : T.degree x = 1 := by
        have hpos := degree_pos_of_tree hT (by omega) x
        have hnot : ¬ 2 ≤ T.degree x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      let p : coreVerts T := ⟨leafParent T x, leafParent_mem_core hT hn hx1⟩
      have hxL : x ∈ leavesAt T p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (leafParent_adj hx1).symm, hx1⟩
      (eLeaf p ⟨x, hxL⟩).1
  let bwd : Fin n → Fin n := fun y =>
    if hy : y ∈ coreVerts T' then (eCore.symm ⟨y, hy⟩).1
    else
      have hy1 : T'.degree y = 1 := by
        have hpos := degree_pos_of_tree hT' (by omega) y
        have hnot : ¬ 2 ≤ T'.degree y := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      let p' : coreVerts T' := ⟨leafParent T' y, leafParent_mem_core hT' hn hy1⟩
      let p : coreVerts T := eCore.symm p'
      have hyL : y ∈ leavesAt T' (eCore p).1 := by
        simp only [p, Equiv.apply_symm_apply]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (leafParent_adj hy1).symm, hy1⟩
      ((eLeaf p).symm ⟨y, hyL⟩).1
  have hfwd_core : ∀ (x : Fin n) (hx : x ∈ coreVerts T), fwd x = (eCore ⟨x, hx⟩).1 := by
    intro x hx; simp [fwd, hx]
  have hbwd_core : ∀ (y : Fin n) (hy : y ∈ coreVerts T'), bwd y = (eCore.symm ⟨y, hy⟩).1 := by
    intro y hy; simp [bwd, hy]
  have hfwd_leaf_mem : ∀ (x : Fin n) (hx : x ∉ coreVerts T),
      fwd x ∈ leavesAt T' (eCore ⟨leafParent T x, leafParent_mem_core hT hn (by
        have hpos := degree_pos_of_tree hT (by omega) x
        have hnot : ¬ 2 ≤ T.degree x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega)⟩).1 := by
    intro x hx
    simp only [fwd, dif_neg hx]
    exact (eLeaf _ _).2
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    by_cases hx : x ∈ coreVerts T
    · rw [hfwd_core x hx, hbwd_core _ (eCore ⟨x, hx⟩).2]
      simp
    · have hx1 : T.degree x = 1 := by
        have hpos := degree_pos_of_tree hT (by omega) x
        have hnot : ¬ 2 ≤ T.degree x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      let p : coreVerts T := ⟨leafParent T x, leafParent_mem_core hT hn hx1⟩
      have hxL : x ∈ leavesAt T p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (leafParent_adj hx1).symm, hx1⟩
      have hy_eq : fwd x = (eLeaf p ⟨x, hxL⟩).1 := by simp [fwd, hx, p]
      have hyL : fwd x ∈ leavesAt T' (eCore p).1 := by rw [hy_eq]; exact (eLeaf p ⟨x, hxL⟩).2
      have hy_deg : T'.degree (fwd x) = 1 := (Finset.mem_filter.mp hyL).2.2
      have hy_notC : fwd x ∉ coreVerts T' := by
        intro hc; have := (Finset.mem_filter.mp hc).2; omega
      have hpar_eq : leafParent T' (fwd x) = (eCore p).1 :=
        leafParent_eq_of_adj hy_deg (Finset.mem_filter.mp hyL).2.1.symm
      simp only [bwd, dif_neg hy_notC]
      have hp'_eq : (⟨leafParent T' (fwd x), leafParent_mem_core hT' hn hy_deg⟩ : coreVerts T') = eCore p :=
        Subtype.ext hpar_eq
      have hp_eq : eCore.symm ⟨leafParent T' (fwd x), leafParent_mem_core hT' hn hy_deg⟩ = p := by
        rw [hp'_eq, Equiv.symm_apply_apply]
      have hres : ∀ (q : coreVerts T) (hq : q = p) (z : leavesAt T' (eCore q).1),
          z.1 = (eLeaf p ⟨x, hxL⟩).1 → ((eLeaf q).symm z).1 = x := by
        intro q hq z hz
        subst hq
        have hz' : z = eLeaf p ⟨x, hxL⟩ := Subtype.ext hz
        rw [hz', Equiv.symm_apply_apply]
      exact hres _ hp_eq _ hy_eq
  have hright : Function.RightInverse bwd fwd := by
    intro y
    by_cases hy : y ∈ coreVerts T'
    · rw [hbwd_core y hy, hfwd_core _ (eCore.symm ⟨y, hy⟩).2]
      simp
    · have hy1 : T'.degree y = 1 := by
        have hpos := degree_pos_of_tree hT' (by omega) y
        have hnot : ¬ 2 ≤ T'.degree y := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      let p' : coreVerts T' := ⟨leafParent T' y, leafParent_mem_core hT' hn hy1⟩
      let p : coreVerts T := eCore.symm p'
      have hyL : y ∈ leavesAt T' (eCore p).1 := by
        simp only [p, Equiv.apply_symm_apply]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (leafParent_adj hy1).symm, hy1⟩
      have hx_eq : bwd y = ((eLeaf p).symm ⟨y, hyL⟩).1 := by simp [bwd, hy, p, p']
      have hxL : bwd y ∈ leavesAt T p.1 := by rw [hx_eq]; exact ((eLeaf p).symm ⟨y, hyL⟩).2
      have hx_deg : T.degree (bwd y) = 1 := (Finset.mem_filter.mp hxL).2.2
      have hx_notC : bwd y ∉ coreVerts T := by
        intro hc; have := (Finset.mem_filter.mp hc).2; omega
      have hpar_eq : leafParent T (bwd y) = p.1 :=
        leafParent_eq_of_adj hx_deg (Finset.mem_filter.mp hxL).2.1.symm
      simp only [fwd, dif_neg hx_notC]
      have hp_eq : (⟨leafParent T (bwd y), leafParent_mem_core hT hn hx_deg⟩ : coreVerts T) = p :=
        Subtype.ext hpar_eq
      have hres : ∀ (q : coreVerts T) (hq : q = p) (z : leavesAt T q.1),
          z.1 = ((eLeaf p).symm ⟨y, hyL⟩).1 → (eLeaf q z).1 = y := by
        intro q hq z hz
        subst hq
        have hz' : z = (eLeaf p).symm ⟨y, hyL⟩ := Subtype.ext hz
        rw [hz']
        exact congrArg Subtype.val ((eLeaf p).apply_symm_apply ⟨y, hyL⟩)
      exact hres _ hp_eq _ hx_eq
  let eAll : Fin n ≃ Fin n := ⟨fwd, bwd, hleft, hright⟩
  refine ⟨⟨eAll, ?_⟩⟩
  intro x y
  by_cases hx : x ∈ coreVerts T <;> by_cases hy : y ∈ coreVerts T
  · simp only [eAll, Equiv.coe_fn_mk, hfwd_core x hx, hfwd_core y hy]
    exact (hAdj ⟨x, hx⟩ ⟨y, hy⟩).symm
  · have hy1 : T.degree y = 1 := by
      have hpos := degree_pos_of_tree hT (by omega) y
      have hnot : ¬ 2 ≤ T.degree y := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    let py : coreVerts T := ⟨leafParent T y, leafParent_mem_core hT hn hy1⟩
    have hyL : y ∈ leavesAt T py.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (leafParent_adj hy1).symm, hy1⟩
    have hfy_L : fwd y ∈ leavesAt T' (eCore py).1 := by
      simp only [fwd, dif_neg hy]; exact (eLeaf py ⟨y, hyL⟩).2
    have hfy_deg : T'.degree (fwd y) = 1 := (Finset.mem_filter.mp hfy_L).2.2
    have hfy_par : leafParent T' (fwd y) = (eCore py).1 :=
      leafParent_eq_of_adj hfy_deg (Finset.mem_filter.mp hfy_L).2.1.symm
    simp only [eAll, Equiv.coe_fn_mk, hfwd_core x hx]
    constructor
    · intro hadj'
      have hEq : (eCore ⟨x, hx⟩).1 = (eCore py).1 := by
        rw [← hfy_par, leafParent_eq_of_adj hfy_deg hadj'.symm]
      have hxpy : (⟨x, hx⟩ : coreVerts T) = py := eCore.injective (Subtype.ext hEq)
      have hx_eq : x = leafParent T y := congrArg Subtype.val hxpy
      rw [hx_eq]
      exact (leafParent_adj hy1).symm
    · intro hadj
      have hEq : leafParent T y = x := leafParent_eq_of_adj hy1 hadj.symm
      have hxpy : (⟨x, hx⟩ : coreVerts T) = py := Subtype.ext hEq.symm
      rw [hxpy]
      exact (Finset.mem_filter.mp hfy_L).2.1
  · have hx1 : T.degree x = 1 := by
      have hpos := degree_pos_of_tree hT (by omega) x
      have hnot : ¬ 2 ≤ T.degree x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    let px : coreVerts T := ⟨leafParent T x, leafParent_mem_core hT hn hx1⟩
    have hxL : x ∈ leavesAt T px.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (leafParent_adj hx1).symm, hx1⟩
    have hfx_L : fwd x ∈ leavesAt T' (eCore px).1 := by
      simp only [fwd, dif_neg hx]; exact (eLeaf px ⟨x, hxL⟩).2
    have hfx_deg : T'.degree (fwd x) = 1 := (Finset.mem_filter.mp hfx_L).2.2
    have hfx_par : leafParent T' (fwd x) = (eCore px).1 :=
      leafParent_eq_of_adj hfx_deg (Finset.mem_filter.mp hfx_L).2.1.symm
    simp only [eAll, Equiv.coe_fn_mk, hfwd_core y hy]
    constructor
    · intro hadj'
      have hEq : (eCore ⟨y, hy⟩).1 = (eCore px).1 := by
        rw [← hfx_par, leafParent_eq_of_adj hfx_deg hadj']
      have hypx : (⟨y, hy⟩ : coreVerts T) = px := eCore.injective (Subtype.ext hEq)
      have hy_eq : y = leafParent T x := congrArg Subtype.val hypx
      rw [hy_eq]
      exact leafParent_adj hx1
    · intro hadj
      have hEq : leafParent T x = y := leafParent_eq_of_adj hx1 hadj
      have hypx : (⟨y, hy⟩ : coreVerts T) = px := Subtype.ext hEq.symm
      rw [hypx]
      exact (Finset.mem_filter.mp hfx_L).2.1.symm
  · have hx1 : T.degree x = 1 := by
      have hpos := degree_pos_of_tree hT (by omega) x
      have hnot : ¬ 2 ≤ T.degree x := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hy1 : T.degree y = 1 := by
      have hpos := degree_pos_of_tree hT (by omega) y
      have hnot : ¬ 2 ≤ T.degree y := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hfx_deg : T'.degree (fwd x) = 1 := (Finset.mem_filter.mp (hfwd_leaf_mem x hx)).2.2
    have hfy_deg : T'.degree (fwd y) = 1 := (Finset.mem_filter.mp (hfwd_leaf_mem y hy)).2.2
    simp only [eAll, Equiv.coe_fn_mk]
    constructor
    · intro hadj'; exact (not_adj_leaves_of_tree hT' hn hadj' hfx_deg hfy_deg).elim
    · intro hadj; exact (not_adj_leaves_of_tree hT hn hadj hx1 hy1).elim

/-! ### Part 4: Core Structure and Main Reconstruction Theorem -/

lemma path_interior_two_neighbors {n : ℕ} {T : SimpleGraph (Fin n)} {u v w : Fin n}
    (p : T.Walk u v) (hnd : p.support.Nodup) (hw : w ∈ p.support) (hwu : w ≠ u) (hwv : w ≠ v) :
    ∃ a b : Fin n, a ≠ b ∧ a ∈ p.support ∧ b ∈ p.support ∧ T.Adj w a ∧ T.Adj w b := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact (hwu hw).elim
  | @cons x y z hxy q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd hw
    obtain ⟨hx_not, hq_nd⟩ := hnd
    have hwq : w ∈ q.support := hw.resolve_left hwu
    by_cases hwy : w = y
    · subst hwy
      cases q with
      | nil => exact (hwv rfl).elim
      | @cons _ c _ hwc q' =>
        have hxc : x ≠ c := by
          intro h
          subst h
          exact hx_not (by simp)
        exact ⟨x, c, hxc, by simp, by simp, hxy.symm, hwc⟩
    · obtain ⟨a, b, hab, haq, hbq, hwa, hwb⟩ := ih hq_nd hwq hwy hwv
      exact ⟨a, b, hab, by simp [haq], by simp [hbq], hwa, hwb⟩

lemma core_connected_walk {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    {u v : Fin n} (hu : u ∈ coreVerts T) (hv : v ∈ coreVerts T) :
    ∃ p : T.Path u v, ∀ w ∈ p.val.support, w ∈ coreVerts T := by
  obtain ⟨p⟩ := hT.1.preconnected u v
  refine ⟨p.toPath, fun w hw => ?_⟩
  by_cases hwu : w = u
  · rwa [hwu]
  · by_cases hwv : w = v
    · rwa [hwv]
    · obtain ⟨a, b, hab, _, _, hwa, hwb⟩ :=
        path_interior_two_neighbors p.toPath.val p.toPath.prop.support_nodup hw hwu hwv
      have hpair : ({a, b} : Finset (Fin n)) ⊆ T.neighborFinset w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (T.mem_neighborFinset w _).mpr hwa
        · exact (T.mem_neighborFinset w _).mpr hwb
      have hcard := Finset.card_le_card hpair
      rw [Finset.card_pair hab, T.card_neighborFinset_eq_degree] at hcard
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩

lemma coreDeg_pos_of_card_ge_two {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    (hC2 : 2 ≤ (coreVerts T).card) {v : Fin n} (hv : v ∈ coreVerts T) : 1 ≤ coreDeg T v := by
  have hex : ∃ u ∈ coreVerts T, u ≠ v := by
    have hpos : 0 < ((coreVerts T).erase v).card := by
      rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
  obtain ⟨u, hu, huv⟩ := hex
  obtain ⟨p, hp⟩ := core_connected_walk hT hn hv hu
  cases hq : p.val with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hvw _ =>
    have hwC : w ∈ coreVerts T := hp w (by rw [hq]; simp)
    have hw2 : 2 ≤ T.degree w := (Finset.mem_filter.mp hwC).2
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, hw2⟩⟩

lemma not_adj_coreLeaves {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    (hC3 : 3 ≤ (coreVerts T).card) {u v : Fin n}
    (hu : u ∈ coreVerts T) (hv : v ∈ coreVerts T) (huv : T.Adj u v)
    (hdu : coreDeg T u = 1) (hdv : coreDeg T v = 1) : False := by
  have hCu : (Finset.univ.filter fun w : Fin n => T.Adj u w ∧ 2 ≤ T.degree w) = {v} := by
    have hmem : v ∈ Finset.univ.filter fun w : Fin n => T.Adj u w ∧ 2 ≤ T.degree w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, (Finset.mem_filter.mp hv).2⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdu
    rw [hw, Finset.mem_singleton] at hmem; subst hmem; exact hw
  have hCv : (Finset.univ.filter fun w : Fin n => T.Adj v w ∧ 2 ≤ T.degree w) = {u} := by
    have hmem : u ∈ Finset.univ.filter fun w : Fin n => T.Adj v w ∧ 2 ≤ T.degree w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdv
    rw [hw, Finset.mem_singleton] at hmem; subst hmem; exact hw
  have hex : ∃ z ∈ coreVerts T, z ≠ u ∧ z ≠ v := by
    have hpos : 0 < (((coreVerts T).erase u).erase v).card := by
      have h1 : ((coreVerts T).erase u).card = (coreVerts T).card - 1 := Finset.card_erase_of_mem hu
      have hv' : v ∈ (coreVerts T).erase u := Finset.mem_erase.mpr ⟨huv.ne.symm, hv⟩
      rw [Finset.card_erase_of_mem hv', h1]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_erase] at hz
    exact ⟨z, hz.2.2, hz.2.1, hz.1⟩
  obtain ⟨z, hz, hzu, hzv⟩ := hex
  obtain ⟨p, hp⟩ := core_connected_walk hT hn hu hz
  have hmem_uv : ∀ {a b : Fin n} (q : T.Walk a b),
      (∀ w ∈ q.support, w ∈ coreVerts T) → (a = u ∨ a = v) → ∀ w ∈ q.support, w = u ∨ w = v := by
    intro a b q
    induction q with
    | nil => intro _ ha w hw; simp at hw; rwa [hw]
    | @cons a b c hab q ih =>
      intro hC ha w hw
      have hbC : b ∈ coreVerts T := hC b (by simp)
      have hb : b = u ∨ b = v := by
        rcases ha with hau | hav
        · right
          rw [hau] at hab
          have : b ∈ Finset.univ.filter fun w : Fin n => T.Adj u w ∧ 2 ≤ T.degree w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, (Finset.mem_filter.mp hbC).2⟩
          rw [hCu, Finset.mem_singleton] at this; exact this
        · left
          rw [hav] at hab
          have : b ∈ Finset.univ.filter fun w : Fin n => T.Adj v w ∧ 2 ≤ T.degree w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, (Finset.mem_filter.mp hbC).2⟩
          rw [hCv, Finset.mem_singleton] at this; exact this
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ha
      · exact ih (fun x hx => hC x (by simp [hx])) hb w hw
  rcases hmem_uv p.val hp (Or.inl rfl) z p.val.end_mem_support with rfl | rfl
  · exact hzu rfl
  · exact hzv rfl

lemma internal_core_connected {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (hn : 3 ≤ n)
    {u v : Fin n} (hu : u ∈ coreVerts T) (hv : v ∈ coreVerts T)
    (hdu : 2 ≤ coreDeg T u) (hdv : 2 ≤ coreDeg T v) :
    ∃ p : T.Path u v, ∀ w ∈ p.val.support, w ∈ coreVerts T ∧ 2 ≤ coreDeg T w := by
  obtain ⟨p, hp⟩ := core_connected_walk hT hn hu hv
  refine ⟨p, fun w hw => ⟨hp w hw, ?_⟩⟩
  by_cases hwu : w = u
  · rwa [hwu]
  · by_cases hwv : w = v
    · rwa [hwv]
    · obtain ⟨a, b, hab, hap, hbp, hwa, hwb⟩ :=
        path_interior_two_neighbors p.val p.prop.support_nodup hw hwu hwv
      have ha2 : 2 ≤ T.degree a := (Finset.mem_filter.mp (hp a hap)).2
      have hb2 : 2 ≤ T.degree b := (Finset.mem_filter.mp (hp b hbp)).2
      have hpair : ({a, b} : Finset (Fin n)) ⊆
          Finset.univ.filter (fun z : Fin n => T.Adj w z ∧ 2 ≤ T.degree z) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, ha2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb, hb2⟩
      have hcard := Finset.card_le_card hpair
      rw [Finset.card_pair hab] at hcard
      exact hcard

lemma main_same_n {n : ℕ} {T T' : SimpleGraph (Fin n)}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hProp : IsProperTree T) (hProp' : IsProperTree T')
    (hIso : ∀ v : Fin n, 2 ≤ T.degree v ∧ 2 ≤ coreDeg T v →
      ∀ w : Fin n, 2 ≤ T.degree w ∧ leafNeighborCount T w = leafNeighborCount T v → w = v)
    (hM : leafWeightMultiset T = leafWeightMultiset T')
    (hsub : ∀ μ : Multiset ℕ, subforestCount T μ = subforestCount T' μ) :
    Nonempty (T ≃g T') := by
  have hn1 : 1 ≤ n := by
    have := Fintype.card_pos_iff.mpr hT.1.nonempty
    rwa [Fintype.card_fin] at this
  by_cases hn2 : n ≤ 2
  · -- For n = 1 or n = 2, any two trees on Fin n are equal!
    have hEq : T = T' := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · have hn_eq2 : n = 2 := by
          have : Fintype.card (Fin n) ≥ 2 := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
          rw [Fintype.card_fin] at this; omega
        -- Every distinct pair in a tree on 2 vertices is adjacent!
        have hadj_of_2 : ∀ (G : SimpleGraph (Fin n)), G.IsTree → G.Adj u v := by
          intro G hG
          obtain ⟨p⟩ := hG.1.preconnected u v
          cases p with
          | nil => exact (huv rfl).elim
          | @cons _ w _ huw _ =>
            have hw : w = v := by
              have hne : w ≠ u := huw.ne.symm
              omega
            rwa [← hw]
        exact ⟨fun _ => hadj_of_2 T' hT', fun _ => hadj_of_2 T hT⟩
    subst hEq
    exact ⟨SimpleGraph.Iso.refl⟩
  have hn : 3 ≤ n := by omega
  have hC_card : (coreVerts T).card = (coreVerts T').card := by
    have := congrArg Multiset.card hM
    simpa [leafWeightMultiset] using this
  have hC_pos : 1 ≤ (coreVerts T).card := by
    by_contra h0
    have hemp : coreVerts T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hL : leafVerts T = Finset.univ := by
      have := coreVerts_union_leafVerts hT hn
      simpa [hemp] using this
    obtain ⟨u⟩ := hT.1.nonempty
    have huL : u ∈ leafVerts T := by rw [hL]; exact Finset.mem_univ u
    have hu1 : T.degree u = 1 := (Finset.mem_filter.mp huL).2
    have hv_adj := leafParent_adj hu1
    have hvL : leafParent T u ∈ leafVerts T := by rw [hL]; exact Finset.mem_univ _
    have hv1 : T.degree (leafParent T u) = 1 := (Finset.mem_filter.mp hvL).2
    exact not_adj_leaves_of_tree hT hn hv_adj hu1 hv1
  -- Case 1: |coreVerts T| = 1
  by_cases hC1 : (coreVerts T).card = 1
  · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hC1
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (hC_card.symm.trans hC1)
    have hmem_u : ∀ x : coreVerts T, x.1 = u := fun x =>
      Finset.mem_singleton.mp (hu_eq ▸ x.2)
    have hmem_v : ∀ y : coreVerts T', y.1 = v := fun y =>
      Finset.mem_singleton.mp (hv_eq ▸ y.2)
    let eCore : coreVerts T ≃ coreVerts T' :=
      ⟨fun _ => ⟨v, by rw [hv_eq]; simp⟩, fun _ => ⟨u, by rw [hu_eq]; simp⟩,
       fun x => Subtype.ext (hmem_u x).symm,
       fun y => Subtype.ext (hmem_v y).symm⟩
    refine iso_of_core_iso hT hT' hn eCore ?_ ?_
    · intro x y
      rw [hmem_u x, hmem_u y]
      simp [eCore]
    · intro x
      have hM1 : leafWeightMultiset T = {weight T u} := by simp [leafWeightMultiset, hu_eq]
      have hM2 : leafWeightMultiset T' = {weight T' v} := by simp [leafWeightMultiset, hv_eq]
      rw [hM1, hM2] at hM
      have hwu : weight T u = weight T' v := Multiset.singleton_inj.mp hM
      simp [eCore, hmem_u x, hwu]
  -- Case 2: |coreVerts T| = 2
  by_cases hC2 : (coreVerts T).card = 2
  · obtain ⟨u₁, u₂, hu12, hu_eq⟩ := Finset.card_eq_two.mp hC2
    obtain ⟨v₁, v₂, hv12, hv_eq⟩ := Finset.card_eq_two.mp (hC_card.symm.trans hC2)
    have hM1 : leafWeightMultiset T = {weight T u₁, weight T u₂} := by
      unfold leafWeightMultiset
      rw [hu_eq, Finset.insert_val_of_notMem (by simp [hu12])]
      simp
    have hM2 : leafWeightMultiset T' = {weight T' v₁, weight T' v₂} := by
      unfold leafWeightMultiset
      rw [hv_eq, Finset.insert_val_of_notMem (by simp [hv12])]
      simp
    rw [hM1, hM2] at hM
    have hmem : weight T u₁ ∈ ({weight T' v₁, weight T' v₂} : Multiset ℕ) := by
      rw [← hM]; exact Multiset.mem_cons_self _ _
    have hpair_wt : ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ coreVerts T' = {w₁, w₂} ∧
        weight T u₁ = weight T' w₁ ∧ weight T u₂ = weight T' w₂ := by
      rcases Multiset.mem_cons.mp hmem with h1 | h1'
      · rw [h1] at hM
        have h2 : weight T u₂ = weight T' v₂ :=
          Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hM)
        exact ⟨v₁, v₂, hv12, hv_eq, h1, h2⟩
      · have h1 : weight T u₁ = weight T' v₂ := Multiset.mem_singleton.mp h1'
        have hcomm : ({weight T' v₁, weight T' v₂} : Multiset ℕ) = {weight T' v₂, weight T' v₁} :=
          Multiset.pair_comm _ _
        rw [hcomm, h1] at hM
        have h2 : weight T u₂ = weight T' v₁ :=
          Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hM)
        exact ⟨v₂, v₁, hv12.symm, by rw [hv_eq, Finset.pair_comm], h1, h2⟩
    obtain ⟨w₁, w₂, hw12, hw_eq, hwt1, hwt2⟩ := hpair_wt
    have hadj_u : T.Adj u₁ u₂ := by
      have hpos := coreDeg_pos_of_card_ge_two hT hn (by omega) (show u₁ ∈ coreVerts T by rw [hu_eq]; simp)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      obtain ⟨_, huz, hz2⟩ := Finset.mem_filter.mp hz
      have hzC : z ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩
      rw [hu_eq, Finset.mem_insert, Finset.mem_singleton] at hzC
      rcases hzC with hzu1 | hzu2
      · rw [hzu1] at huz; exact (T.loopless.irrefl u₁ huz).elim
      · rwa [hzu2] at huz
    have hadj_w : T'.Adj w₁ w₂ := by
      have hpos := coreDeg_pos_of_card_ge_two hT' hn (by omega) (show w₁ ∈ coreVerts T' by rw [hw_eq]; simp)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      obtain ⟨_, hwz, hz2⟩ := Finset.mem_filter.mp hz
      have hzC : z ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩
      rw [hw_eq, Finset.mem_insert, Finset.mem_singleton] at hzC
      rcases hzC with hzw1 | hzw2
      · rw [hzw1] at hwz; exact (T'.loopless.irrefl w₁ hwz).elim
      · rwa [hzw2] at hwz
    have hmem_u2 : ∀ x : coreVerts T, x.1 = u₁ ∨ x.1 = u₂ := fun x => by
      have h1 : x.1 ∈ ({u₁, u₂} : Finset (Fin n)) := hu_eq ▸ x.2
      simpa using h1
    have hmem_w2 : ∀ y : coreVerts T', y.1 = w₁ ∨ y.1 = w₂ := fun y => by
      have h1 : y.1 ∈ ({w₁, w₂} : Finset (Fin n)) := hw_eq ▸ y.2
      simpa using h1
    let eCore : coreVerts T ≃ coreVerts T' :=
      ⟨fun x => if x.1 = u₁ then ⟨w₁, by rw [hw_eq]; simp⟩ else ⟨w₂, by rw [hw_eq]; simp⟩,
       fun y => if y.1 = w₁ then ⟨u₁, by rw [hu_eq]; simp⟩ else ⟨u₂, by rw [hu_eq]; simp⟩,
       fun x => by
         rcases hmem_u2 x with h | h <;> apply Subtype.ext <;> simp [h, hu12.symm, hw12.symm],
       fun y => by
         rcases hmem_w2 y with h | h <;> apply Subtype.ext <;> simp [h, hu12.symm, hw12.symm]⟩
    refine iso_of_core_iso hT hT' hn eCore ?_ ?_
    · intro x y
      rcases hmem_u2 x with hx | hx <;> rcases hmem_u2 y with hy | hy
      · simp [eCore, hx, hy]
      · simp [eCore, hx, hy, hu12.symm, hadj_u, hadj_w]
      · simp [eCore, hx, hy, hu12.symm, hadj_u.symm, hadj_w.symm]
      · simp [eCore, hx, hy, hu12.symm]
    · intro x
      rcases hmem_u2 x with hx | hx
      · simp [eCore, hx, hwt1]
      · simp [eCore, hx, hu12.symm, hwt2]
  -- Case 3: |coreVerts T| ≥ 3 (Main Multiplicity-Isolated Reconstruction!)
  have hC3 : 3 ≤ (coreVerts T).card := by omega
  have hC3' : 3 ≤ (coreVerts T').card := by omega
  have hEdgeEq : ∀ a b : ℕ, (coreEdgesWith T a b).card = (coreEdgesWith T' a b).card :=
    card_coreEdgesWith_eq hT hT' hProp hProp' hn hM hsub
  let I : Finset (Fin n) := (coreVerts T).filter fun v => 2 ≤ coreDeg T v
  let A : Finset ℕ := I.image (weight T)
  have hwt_uniq : ∀ v ∈ I, ∀ w ∈ coreVerts T, weight T w = weight T v → w = v := by
    intro v hv w hw hweq
    obtain ⟨hvC, hdv⟩ := Finset.mem_filter.mp hv
    have hv2 : 2 ≤ T.degree v := (Finset.mem_filter.mp hvC).2
    have hw2 : 2 ≤ T.degree w := (Finset.mem_filter.mp hw).2
    have hln : leafNeighborCount T w = leafNeighborCount T v := by
      unfold weight at hweq; omega
    exact hIso v ⟨hv2, hdv⟩ w ⟨hw2, hln⟩
  have hcount_one : ∀ v ∈ I, Multiset.count (weight T v) (leafWeightMultiset T) = 1 := by
    intro v hv
    have hvC : v ∈ coreVerts T := (Finset.mem_filter.mp hv).1
    unfold leafWeightMultiset
    rw [Multiset.count_map]
    have hfilt : (coreVerts T).val.filter (fun w => weight T v = weight T w) = {v} := by
      change ((coreVerts T).filter (fun w => weight T v = weight T w)).val = ({v} : Finset (Fin n)).val
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hwC, hEq⟩ => hwt_uniq v hv w hwC hEq.symm, fun h => by subst h; exact ⟨hvC, rfl⟩⟩
    rw [hfilt]; simp
  have huniq' : ∀ v ∈ I, ∃! v' ∈ coreVerts T', weight T' v' = weight T v := by
    intro v hv
    have hc1 : Multiset.count (weight T v) (leafWeightMultiset T') = 1 := by
      rw [← hM]; exact hcount_one v hv
    have hfilt_card : ((coreVerts T').filter (fun w' => weight T v = weight T' w')).card = 1 := by
      have h1 : Multiset.count (weight T v) (leafWeightMultiset T') =
          ((coreVerts T').filter (fun w' => weight T v = weight T' w')).card := by
        unfold leafWeightMultiset
        rw [Multiset.count_map]
        rfl
      linarith
    obtain ⟨v', hv'eq⟩ := Finset.card_eq_one.mp hfilt_card
    have hv'mem : v' ∈ (coreVerts T').filter (fun w' => weight T v = weight T' w') := by
      rw [hv'eq]; simp
    obtain ⟨hv'C, hwt'⟩ := Finset.mem_filter.mp hv'mem
    refine ⟨v', ⟨hv'C, hwt'.symm⟩, fun w' ⟨hw'C, hw't⟩ => ?_⟩
    have : w' ∈ (coreVerts T').filter (fun z => weight T v = weight T' z) :=
      Finset.mem_filter.mpr ⟨hw'C, hw't.symm⟩
    rw [hv'eq, Finset.mem_singleton] at this
    exact this
  let φ : Fin n → Fin n := fun v =>
    if hv : v ∈ I then Classical.choose (huniq' v hv) else v
  have hφ_mem : ∀ v ∈ I, φ v ∈ coreVerts T' := fun v hv => by
    simp only [φ, dif_pos hv]; exact (Classical.choose_spec (huniq' v hv)).1.1
  have hφ_wt : ∀ v ∈ I, weight T' (φ v) = weight T v := fun v hv => by
    simp only [φ, dif_pos hv]; exact (Classical.choose_spec (huniq' v hv)).1.2
  have hφ_uniq : ∀ v ∈ I, ∀ w' ∈ coreVerts T', weight T' w' = weight T v → w' = φ v := fun v hv w' hw' hwt => by
    simp only [φ, dif_pos hv]
    exact (Classical.choose_spec (huniq' v hv)).2 w' ⟨hw', hwt⟩
  have hφ_inj : Set.InjOn φ (I : Set (Fin n)) := by
    intro u hu v hv heq
    have hwt : weight T u = weight T v := by
      rw [← hφ_wt u hu, ← hφ_wt v hv, heq]
    exact hwt_uniq v hv u (Finset.mem_filter.mp hu).1 hwt
  let I' : Finset (Fin n) := I.image φ
  have hI'_sub : I' ⊆ coreVerts T' := by
    intro v' hv'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    exact hφ_mem v hv
  have hI'_iff_A : ∀ v' ∈ coreVerts T', v' ∈ I' ↔ weight T' v' ∈ A := by
    intro v' hv'
    constructor
    · intro hv'I
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'I
      rw [hφ_wt v hv]
      exact Finset.mem_image_of_mem _ hv
    · intro hwA
      obtain ⟨v, hv, hwt⟩ := Finset.mem_image.mp hwA
      have heq := hφ_uniq v hv v' hv' hwt.symm
      rw [heq]
      exact Finset.mem_image_of_mem _ hv
  -- Adjacency equivalence on I
  have hAdj_I : ∀ u ∈ I, ∀ v ∈ I, T.Adj u v ↔ T'.Adj (φ u) (φ v) := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp [T.loopless, T'.loopless]
    · have hcardT : (coreEdgesWith T (weight T u) (weight T v)).card = if T.Adj u v then 1 else 0 := by
        have hset : coreEdgesWith T (weight T u) (weight T v) =
            if T.Adj u v then {s(u, v)} else ∅ := by
          ext e
          by_cases hadj : T.Adj u v
          · rw [if_pos hadj]
            simp only [coreEdgesWith, coreEdges, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨heT, hdeg⟩, hmap⟩
              rcases e with ⟨x, y⟩
              have hxC : x ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg x (by simp)⟩
              have hyC : y ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg y (by simp)⟩
              rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [hwt_uniq u hu x hxC h1, hwt_uniq v hv y hyC h2]
              · rw [hwt_uniq v hv x hxC h1, hwt_uniq u hu y hyC h2, Sym2.eq_swap]
            · rintro rfl
              refine ⟨⟨T.mem_edgeFinset.mpr hadj, fun w hw => ?_⟩, rfl⟩
              simp only [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
              · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          · rw [if_neg hadj]
            simp only [coreEdgesWith, coreEdges, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨heT, hdeg⟩, hmap⟩
            rcases e with ⟨x, y⟩
            have hxy : T.Adj x y := T.mem_edgeFinset.mp heT
            have hxC : x ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg x (by simp)⟩
            have hyC : y ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg y (by simp)⟩
            rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hwt_uniq u hu x hxC h1, hwt_uniq v hv y hyC h2] at hxy; exact hadj hxy
            · rw [hwt_uniq v hv x hxC h1, hwt_uniq u hu y hyC h2] at hxy; exact hadj hxy.symm
        rw [hset]; split_ifs <;> simp
      have hcardT' : (coreEdgesWith T' (weight T u) (weight T v)).card = if T'.Adj (φ u) (φ v) then 1 else 0 := by
        have hset : coreEdgesWith T' (weight T u) (weight T v) =
            if T'.Adj (φ u) (φ v) then {s(φ u, φ v)} else ∅ := by
          ext e
          by_cases hadj : T'.Adj (φ u) (φ v)
          · rw [if_pos hadj]
            simp only [coreEdgesWith, coreEdges, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨heT', hdeg⟩, hmap⟩
              rcases e with ⟨x, y⟩
              have hxC : x ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg x (by simp)⟩
              have hyC : y ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg y (by simp)⟩
              rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [hφ_uniq u hu x hxC h1, hφ_uniq v hv y hyC h2]
              · rw [hφ_uniq v hv x hxC h1, hφ_uniq u hu y hyC h2, Sym2.eq_swap]
            · rintro rfl
              refine ⟨⟨T'.mem_edgeFinset.mpr hadj, fun w hw => ?_⟩, ?_⟩
              · simp only [Sym2.mem_iff] at hw
                rcases hw with rfl | rfl
                · exact (Finset.mem_filter.mp (hφ_mem u hu)).2
                · exact (Finset.mem_filter.mp (hφ_mem v hv)).2
              · simp [hφ_wt u hu, hφ_wt v hv]
          · rw [if_neg hadj]
            simp only [coreEdgesWith, coreEdges, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨heT', hdeg⟩, hmap⟩
            rcases e with ⟨x, y⟩
            have hxy : T'.Adj x y := T'.mem_edgeFinset.mp heT'
            have hxC : x ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg x (by simp)⟩
            have hyC : y ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg y (by simp)⟩
            rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hφ_uniq u hu x hxC h1, hφ_uniq v hv y hyC h2] at hxy; exact hadj hxy
            · rw [hφ_uniq v hv x hxC h1, hφ_uniq u hu y hyC h2] at hxy; exact hadj hxy.symm
        rw [hset]; split_ifs <;> simp
      have heq := hEdgeEq (weight T u) (weight T v)
      rw [hcardT, hcardT'] at heq
      by_cases h1 : T.Adj u v <;> by_cases h2 : T'.Adj (φ u) (φ v) <;> simp [h1, h2] at heq ⊢
  -- No core edge in T' connects two vertices outside I'
  have hno_ext' : ∀ u' ∈ coreVerts T' \ I', ∀ v' ∈ coreVerts T' \ I', ¬ T'.Adj u' v' := by
    intro u' hu' v' hv' hadj'
    obtain ⟨hu'C, hu'nI⟩ := Finset.mem_sdiff.mp hu'
    obtain ⟨hv'C, hv'nI⟩ := Finset.mem_sdiff.mp hv'
    have hau : weight T' u' ∉ A := fun h => hu'nI ((hI'_iff_A u' hu'C).mpr h)
    have hav : weight T' v' ∉ A := fun h => hv'nI ((hI'_iff_A v' hv'C).mpr h)
    have hpos' : 0 < (coreEdgesWith T' (weight T' u') (weight T' v')).card := by
      refine Finset.card_pos.mpr ⟨s(u', v'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨T'.mem_edgeFinset.mpr hadj', fun w hw => ?_⟩, rfl⟩⟩
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact (Finset.mem_filter.mp hu'C).2
      · exact (Finset.mem_filter.mp hv'C).2
    rw [← hEdgeEq] at hpos'
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos'
    obtain ⟨heC, hmap⟩ := Finset.mem_filter.mp he
    obtain ⟨heT, hdeg⟩ := Finset.mem_filter.mp heC
    rcases e with ⟨u, v⟩
    have huv : T.Adj u v := T.mem_edgeFinset.mp heT
    have huC : u ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg u (by simp)⟩
    have hvC : v ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg v (by simp)⟩
    have hu_nI : u ∉ I := by
      intro hI
      have hwA : weight T u ∈ A := Finset.mem_image_of_mem _ hI
      rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hau (h1 ▸ hwA)
      · exact hav (h1 ▸ hwA)
    have hv_nI : v ∉ I := by
      intro hI
      have hwA : weight T v ∈ A := Finset.mem_image_of_mem _ hI
      rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hav (h2 ▸ hwA)
      · exact hau (h2 ▸ hwA)
    have hdu1 : coreDeg T u = 1 := by
      have hpos := coreDeg_pos_of_card_ge_two hT hn (by omega) huC
      have hlt : ¬ 2 ≤ coreDeg T u := fun h => hu_nI (Finset.mem_filter.mpr ⟨huC, h⟩)
      omega
    have hdv1 : coreDeg T v = 1 := by
      have hpos := coreDeg_pos_of_card_ge_two hT hn (by omega) hvC
      have hlt : ¬ 2 ≤ coreDeg T v := fun h => hv_nI (Finset.mem_filter.mpr ⟨hvC, h⟩)
      omega
    exact not_adj_coreLeaves hT hn hC3 huC hvC huv hdu1 hdv1
  -- Connectivity of I' in T'
  have hI'_conn : ∀ u' ∈ I', ∀ v' ∈ I',
      ∃ p' : T'.Path u' v', ∀ w' ∈ p'.val.support, w' ∈ I' := by
    intro u' hu' v' hv'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    obtain ⟨p, hp⟩ := internal_core_connected hT hn (Finset.mem_filter.mp hu).1
      (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    -- Map p.val along φ into a walk in T' staying inside I'
    have hmap_walk : ∀ {a b : Fin n} (q : T.Walk a b),
        (∀ w ∈ q.support, w ∈ I) → ∃ q' : T'.Walk (φ a) (φ b), ∀ w' ∈ q'.support, w' ∈ I' := by
      intro a b q
      induction q with
      | nil =>
        intro hq
        exact ⟨SimpleGraph.Walk.nil, fun w' hw' => by
          simp at hw'; rw [hw']; exact Finset.mem_image_of_mem _ (hq _ (by simp))⟩
      | @cons a b c hab q ih =>
        intro hq
        have haI : a ∈ I := hq a (by simp)
        have hbI : b ∈ I := hq b (by simp)
        obtain ⟨q', hq'⟩ := ih (fun w hw => hq w (by simp [hw]))
        have hab' : T'.Adj (φ a) (φ b) := (hAdj_I a haI b hbI).mp hab
        refine ⟨SimpleGraph.Walk.cons hab' q', fun w' hw' => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw'
        rcases hw' with rfl | hw'
        · exact Finset.mem_image_of_mem _ haI
        · exact hq' w' hw'
    obtain ⟨q', hq'⟩ := hmap_walk p.val (fun w hw => Finset.mem_filter.mpr (hp w hw))
    exact ⟨q'.toPath, fun w' hw' => hq' w' (SimpleGraph.Walk.support_toPath_subset q' hw')⟩
  -- Every vertex in coreVerts T \ I has a unique neighbor in I, and same for coreVerts T' \ I'
  have huniq_par : ∀ y ∈ coreVerts T \ I, ∃! v ∈ I, T.Adj y v := by
    intro y hy
    obtain ⟨hyC, hynI⟩ := Finset.mem_sdiff.mp hy
    have hdy1 : coreDeg T y = 1 := by
      have hpos := coreDeg_pos_of_card_ge_two hT hn (by omega) hyC
      have hlt : ¬ 2 ≤ coreDeg T y := fun h => hynI (Finset.mem_filter.mpr ⟨hyC, h⟩)
      omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdy1
    have hv_mem : v ∈ Finset.univ.filter (fun u : Fin n => T.Adj y u ∧ 2 ≤ T.degree u) := by
      rw [hv_eq]; simp
    obtain ⟨_, hyv, hv2⟩ := Finset.mem_filter.mp hv_mem
    have hvC : v ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩
    have hvI : v ∈ I := by
      by_contra hvnI
      have hdv1 : coreDeg T v = 1 := by
        have hpos := coreDeg_pos_of_card_ge_two hT hn (by omega) hvC
        have hlt : ¬ 2 ≤ coreDeg T v := fun h => hvnI (Finset.mem_filter.mpr ⟨hvC, h⟩)
        omega
      exact not_adj_coreLeaves hT hn hC3 hyC hvC hyv hdy1 hdv1
    refine ⟨v, ⟨hvI, hyv⟩, fun w ⟨hwI, hyw⟩ => ?_⟩
    have hw_mem : w ∈ Finset.univ.filter (fun u : Fin n => T.Adj y u ∧ 2 ≤ T.degree u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw, (Finset.mem_filter.mp (Finset.mem_filter.mp hwI).1).2⟩
    rw [hv_eq, Finset.mem_singleton] at hw_mem
    exact hw_mem
  have huniq_par' : ∀ y' ∈ coreVerts T' \ I', ∃! v' ∈ I', T'.Adj y' v' := by
    intro y' hy'
    obtain ⟨hy'C, hy'nI⟩ := Finset.mem_sdiff.mp hy'
    have hpos := coreDeg_pos_of_card_ge_two hT' hn (by omega) hy'C
    obtain ⟨v', hv'mem⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, hy'v', hv'2⟩ := Finset.mem_filter.mp hv'mem
    have hv'C : v' ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'2⟩
    have hv'I : v' ∈ I' := by
      by_contra hnot
      exact hno_ext' y' hy' v' (Finset.mem_sdiff.mpr ⟨hv'C, hnot⟩) hy'v'
    refine ⟨v', ⟨hv'I, hy'v'⟩, fun w' ⟨hw'I, hy'w'⟩ => ?_⟩
    by_contra hne
    obtain ⟨p', hp'⟩ := hI'_conn w' hw'I v' hv'I
    have hy'not : y' ∉ p'.val.support := fun hmem => hy'nI (hp' y' hmem)
    have hpath_yv : (SimpleGraph.Walk.cons hy'w' p'.val).IsPath :=
      SimpleGraph.Walk.IsPath.cons p'.prop hy'not
    let cyc : T'.Walk y' y' := SimpleGraph.Walk.cons hy'v' (SimpleGraph.Walk.cons hy'w' p'.val).reverse
    have hnot_edge : s(y', v') ∉ (SimpleGraph.Walk.cons hy'w' p'.val).edges := by
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
      constructor
      · intro hsym
        rcases Sym2.eq_iff.mp hsym with ⟨_, hEq⟩ | ⟨h1, _⟩
        · exact hne hEq.symm
        · exact hy'w'.ne h1
      · intro hmem
        have : y' ∈ p'.val.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p'.val hmem
        exact hy'not this
    have hcyc : cyc.IsCycle :=
      isCycle_cons_of_isPath hy'v' (SimpleGraph.Walk.cons hy'w' p'.val).reverse hpath_yv.reverse
        (by simpa [Sym2.eq_swap, and_comm] using hnot_edge)
    exact hT'.isAcyclic cyc hcyc
  -- Match core-leaves grouped by (v ∈ I, w ∉ A)
  let cLeaves (v : Fin n) (w : ℕ) : Finset (Fin n) :=
    (coreVerts T \ I).filter fun y => T.Adj y v ∧ weight T y = w
  let cLeaves' (v : Fin n) (w : ℕ) : Finset (Fin n) :=
    (coreVerts T' \ I').filter fun y' => T'.Adj y' (φ v) ∧ weight T' y' = w
  have hcLeaves_card : ∀ v ∈ I, ∀ w : ℕ, w ∉ A → (cLeaves v w).card = (cLeaves' v w).card := by
    intro v hv w hwA
    have hT_eq : (cLeaves v w).card = (coreEdgesWith T (weight T v) w).card := by
      refine Finset.card_bij (fun y _ => s(v, y)) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyS, hyv, hyw⟩ := Finset.mem_filter.mp hy
        have hyC := (Finset.mem_sdiff.mp hyS).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨T.mem_edgeFinset.mpr hyv.symm, fun z hz => ?_⟩, ?_⟩
        · simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          · exact (Finset.mem_filter.mp hyC).2
        · simp [hyw]
      · intro y₁ _ y₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      · intro e he
        obtain ⟨heC, hmap⟩ := Finset.mem_filter.mp he
        obtain ⟨heT, hdeg⟩ := Finset.mem_filter.mp heC
        rcases e with ⟨a, b⟩
        have hab : T.Adj a b := T.mem_edgeFinset.mp heT
        have haC : a ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg a (by simp)⟩
        have hbC : b ∈ coreVerts T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg b (by simp)⟩
        rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hav : a = v := hwt_uniq v hv a haC h1
          subst hav
          have hbnI : b ∉ I := fun hI => hwA (h2 ▸ Finset.mem_image_of_mem _ hI)
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbC, hbnI⟩, hab.symm, h2⟩, rfl⟩
        · have hbv : b = v := hwt_uniq v hv b hbC h2
          subst hbv
          have hanI : a ∉ I := fun hI => hwA (h1 ▸ Finset.mem_image_of_mem _ hI)
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haC, hanI⟩, hab, h1⟩, Sym2.eq_swap⟩
    have hT'_eq : (cLeaves' v w).card = (coreEdgesWith T' (weight T v) w).card := by
      refine Finset.card_bij (fun y' _ => s(φ v, y')) ?_ ?_ ?_
      · intro y' hy'
        obtain ⟨hy'S, hy'v, hy'w⟩ := Finset.mem_filter.mp hy'
        have hy'C := (Finset.mem_sdiff.mp hy'S).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨T'.mem_edgeFinset.mpr hy'v.symm, fun z hz => ?_⟩, ?_⟩
        · simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact (Finset.mem_filter.mp (hφ_mem v hv)).2
          · exact (Finset.mem_filter.mp hy'C).2
        · simp [hφ_wt v hv, hy'w]
      · intro y₁ _ y₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      · intro e he
        obtain ⟨heC, hmap⟩ := Finset.mem_filter.mp he
        obtain ⟨heT', hdeg⟩ := Finset.mem_filter.mp heC
        rcases e with ⟨a, b⟩
        have hab : T'.Adj a b := T'.mem_edgeFinset.mp heT'
        have haC : a ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg a (by simp)⟩
        have hbC : b ∈ coreVerts T' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg b (by simp)⟩
        rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hav : a = φ v := hφ_uniq v hv a haC h1
          subst hav
          have hbnI : b ∉ I' := fun hI' => hwA (h2 ▸ (hI'_iff_A b hbC).mp hI')
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbC, hbnI⟩, hab.symm, h2⟩, rfl⟩
        · have hbv : b = φ v := hφ_uniq v hv b hbC h2
          subst hbv
          have hanI : a ∉ I' := fun hI' => hwA (h1 ▸ (hI'_iff_A a haC).mp hI')
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haC, hanI⟩, hab, h1⟩, Sym2.eq_swap⟩
    rw [hT_eq, hT'_eq, hEdgeEq]
  -- Choose bijections on each fiber cLeaves v w ≃ cLeaves' v w
  have hCL_eq : ∀ (v : Fin n) (w : ℕ), v ∈ I → w ∉ A → Nonempty ((cLeaves v w) ≃ (cLeaves' v w)) :=
    fun v w hv hw => ⟨Fintype.equivOfCardEq (by simp [hcLeaves_card v hv w hw])⟩
  let eCL (v : Fin n) (w : ℕ) (hv : v ∈ I) (hw : w ∉ A) : (cLeaves v w) ≃ (cLeaves' v w) :=
    Classical.choice (hCL_eq v w hv hw)
  -- Helper: unique parent in I for y ∈ coreVerts T \ I, and unique parent in I (via φ) for y' ∈ coreVerts T' \ I'
  let cPar (y : Fin n) (hy : y ∈ coreVerts T \ I) : Fin n := Classical.choose (huniq_par y hy)
  have hcPar_I : ∀ y hy, cPar y hy ∈ I := fun y hy => (Classical.choose_spec (huniq_par y hy)).1.1
  have hcPar_adj : ∀ y hy, T.Adj y (cPar y hy) := fun y hy => (Classical.choose_spec (huniq_par y hy)).1.2
  have hcPar_uniq : ∀ y hy v, v ∈ I → T.Adj y v → v = cPar y hy :=
    fun y hy v hv hadj => (Classical.choose_spec (huniq_par y hy)).2 v ⟨hv, hadj⟩
  have hcPar_notA : ∀ y (hy : y ∈ coreVerts T \ I), weight T y ∉ A := by
    intro y hy hwA
    obtain ⟨v, hv, hwt⟩ := Finset.mem_image.mp hwA
    have : y = v := hwt_uniq v hv y (Finset.mem_sdiff.mp hy).1 hwt.symm
    exact (Finset.mem_sdiff.mp hy).2 (this ▸ hv)
  -- For y' ∈ coreVerts T' \ I', unique preimage in I of its unique neighbor in I'
  have huniq_par'_pre : ∀ y' ∈ coreVerts T' \ I', ∃! v ∈ I, T'.Adj y' (φ v) := by
    intro y' hy'
    obtain ⟨v', ⟨hv'I, hy'v'⟩, huniq⟩ := huniq_par' y' hy'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'I
    refine ⟨v, ⟨hv, hy'v'⟩, fun u ⟨hu, hy'u⟩ => ?_⟩
    have hEq : φ u = φ v := huniq (φ u) ⟨Finset.mem_image_of_mem _ hu, hy'u⟩
    exact hφ_inj hu hv hEq
  let cPar' (y' : Fin n) (hy' : y' ∈ coreVerts T' \ I') : Fin n := Classical.choose (huniq_par'_pre y' hy')
  have hcPar'_I : ∀ y' hy', cPar' y' hy' ∈ I := fun y' hy' => (Classical.choose_spec (huniq_par'_pre y' hy')).1.1
  have hcPar'_adj : ∀ y' hy', T'.Adj y' (φ (cPar' y' hy')) := fun y' hy' =>
    (Classical.choose_spec (huniq_par'_pre y' hy')).1.2
  have hcPar'_uniq : ∀ y' hy' v, v ∈ I → T'.Adj y' (φ v) → v = cPar' y' hy' :=
    fun y' hy' v hv hadj => (Classical.choose_spec (huniq_par'_pre y' hy')).2 v ⟨hv, hadj⟩
  have hcPar'_notA : ∀ y' (hy' : y' ∈ coreVerts T' \ I'), weight T' y' ∉ A := fun y' hy' hA =>
    (Finset.mem_sdiff.mp hy').2 ((hI'_iff_A y' (Finset.mem_sdiff.mp hy').1).mpr hA)
  -- Construct eCore : coreVerts T ≃ coreVerts T'
  let fwdC : coreVerts T → coreVerts T' := fun x =>
    if hx : x.1 ∈ I then ⟨φ x.1, hφ_mem x.1 hx⟩
    else
      have hxS : x.1 ∈ coreVerts T \ I := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
      let v := cPar x.1 hxS
      have hx_cl : x.1 ∈ cLeaves v (weight T x.1) :=
        Finset.mem_filter.mpr ⟨hxS, hcPar_adj x.1 hxS, rfl⟩
      let y' := eCL v (weight T x.1) (hcPar_I x.1 hxS) (hcPar_notA x.1 hxS) ⟨x.1, hx_cl⟩
      ⟨y'.1, (Finset.mem_sdiff.mp (Finset.mem_filter.mp y'.2).1).1⟩
  let bwdC : coreVerts T' → coreVerts T := fun y =>
    if hy : y.1 ∈ I' then
      have hex : ∃ v ∈ I, φ v = y.1 := Finset.mem_image.mp hy
      ⟨Classical.choose hex, (Finset.mem_filter.mp (Classical.choose_spec hex).1).1⟩
    else
      have hyS : y.1 ∈ coreVerts T' \ I' := Finset.mem_sdiff.mpr ⟨y.2, hy⟩
      let v := cPar' y.1 hyS
      have hy_cl : y.1 ∈ cLeaves' v (weight T' y.1) :=
        Finset.mem_filter.mpr ⟨hyS, hcPar'_adj y.1 hyS, rfl⟩
      let x := (eCL v (weight T' y.1) (hcPar'_I y.1 hyS) (hcPar'_notA y.1 hyS)).symm ⟨y.1, hy_cl⟩
      ⟨x.1, (Finset.mem_sdiff.mp (Finset.mem_filter.mp x.2).1).1⟩
  have hleftC : Function.LeftInverse bwdC fwdC := by
    intro x
    apply Subtype.ext
    by_cases hx : x.1 ∈ I
    · have h1 : (fwdC x).1 = φ x.1 := by simp [fwdC, hx]
      have h2 : (fwdC x).1 ∈ I' := by rw [h1]; exact Finset.mem_image_of_mem _ hx
      simp only [bwdC, dif_pos h2]
      have hex : ∃ v ∈ I, φ v = (fwdC x).1 := Finset.mem_image.mp h2
      have hspec := Classical.choose_spec hex
      exact hφ_inj hspec.1 hx (hspec.2.trans h1)
    · have hxS : x.1 ∈ coreVerts T \ I := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
      let v := cPar x.1 hxS
      have hvI : v ∈ I := hcPar_I x.1 hxS
      have hwA : weight T x.1 ∉ A := hcPar_notA x.1 hxS
      have hx_cl : x.1 ∈ cLeaves v (weight T x.1) :=
        Finset.mem_filter.mpr ⟨hxS, hcPar_adj x.1 hxS, rfl⟩
      have h1 : (fwdC x).1 = (eCL v (weight T x.1) hvI hwA ⟨x.1, hx_cl⟩).1 := by
        simp [fwdC, hx, v]
      have hy'_cl : (fwdC x).1 ∈ cLeaves' v (weight T x.1) := by
        rw [h1]; exact (eCL v (weight T x.1) hvI hwA ⟨x.1, hx_cl⟩).2
      obtain ⟨hy'S, hy'adj, hy'wt⟩ := Finset.mem_filter.mp hy'_cl
      have hy'nI : (fwdC x).1 ∉ I' := (Finset.mem_sdiff.mp hy'S).2
      simp only [bwdC, dif_neg hy'nI]
      have hv_eq : cPar' (fwdC x).1 hy'S = v := (hcPar'_uniq (fwdC x).1 hy'S v hvI hy'adj).symm
      have hres : ∀ (v2 : Fin n) (w2 : ℕ) (hv2 : v2 ∈ I) (hw2 : w2 ∉ A)
          (heqv : v2 = v) (heqw : w2 = weight T x.1) (z : cLeaves' v2 w2),
          z.1 = (eCL v (weight T x.1) hvI hwA ⟨x.1, hx_cl⟩).1 →
          ((eCL v2 w2 hv2 hw2).symm z).1 = x.1 := by
        intro v2 w2 hv2 hw2 heqv heqw z hz
        subst heqv; subst heqw
        have hz' : z = eCL v (weight T x.1) hvI hwA ⟨x.1, hx_cl⟩ := Subtype.ext hz
        rw [hz', Equiv.symm_apply_apply]
      exact hres (cPar' (fwdC x).1 hy'S) (weight T' (fwdC x).1)
        (hcPar'_I (fwdC x).1 hy'S) (hcPar'_notA (fwdC x).1 hy'S) hv_eq hy'wt _ h1
  have hrightC : Function.RightInverse bwdC fwdC := by
    intro y
    apply Subtype.ext
    by_cases hy : y.1 ∈ I'
    · have hex : ∃ v ∈ I, φ v = y.1 := Finset.mem_image.mp hy
      have h1 : (bwdC y).1 = Classical.choose hex := by simp [bwdC, hy]
      have h2 : (bwdC y).1 ∈ I := by rw [h1]; exact (Classical.choose_spec hex).1
      simp only [fwdC, dif_pos h2, h1]
      exact (Classical.choose_spec hex).2
    · have hyS : y.1 ∈ coreVerts T' \ I' := Finset.mem_sdiff.mpr ⟨y.2, hy⟩
      let v := cPar' y.1 hyS
      have hvI : v ∈ I := hcPar'_I y.1 hyS
      have hwA : weight T' y.1 ∉ A := hcPar'_notA y.1 hyS
      have hy_cl : y.1 ∈ cLeaves' v (weight T' y.1) :=
        Finset.mem_filter.mpr ⟨hyS, hcPar'_adj y.1 hyS, rfl⟩
      have h1 : (bwdC y).1 = ((eCL v (weight T' y.1) hvI hwA).symm ⟨y.1, hy_cl⟩).1 := by
        simp [bwdC, hy, v]
      have hx_cl : (bwdC y).1 ∈ cLeaves v (weight T' y.1) := by
        rw [h1]; exact ((eCL v (weight T' y.1) hvI hwA).symm ⟨y.1, hy_cl⟩).2
      obtain ⟨hxS, hxadj, hxwt⟩ := Finset.mem_filter.mp hx_cl
      have hxnI : (bwdC y).1 ∉ I := (Finset.mem_sdiff.mp hxS).2
      simp only [fwdC, dif_neg hxnI]
      have hv_eq : cPar (bwdC y).1 hxS = v := (hcPar_uniq (bwdC y).1 hxS v hvI hxadj).symm
      have hres : ∀ (v2 : Fin n) (w2 : ℕ) (hv2 : v2 ∈ I) (hw2 : w2 ∉ A)
          (heqv : v2 = v) (heqw : w2 = weight T' y.1) (z : cLeaves v2 w2),
          z.1 = ((eCL v (weight T' y.1) hvI hwA).symm ⟨y.1, hy_cl⟩).1 →
          (eCL v2 w2 hv2 hw2 z).1 = y.1 := by
        intro v2 w2 hv2 hw2 heqv heqw z hz
        subst heqv; subst heqw
        have hz' : z = (eCL v (weight T' y.1) hvI hwA).symm ⟨y.1, hy_cl⟩ := Subtype.ext hz
        rw [hz', Equiv.apply_symm_apply]
      exact hres (cPar (bwdC y).1 hxS) (weight T (bwdC y).1)
        (hcPar_I (bwdC y).1 hxS) (hcPar_notA (bwdC y).1 hxS) hv_eq hxwt _ h1
  let eCore : coreVerts T ≃ coreVerts T' := ⟨fwdC, bwdC, hleftC, hrightC⟩
  -- Verify eCore preserves adjacency and weight
  refine iso_of_core_iso hT hT' hn eCore ?_ ?_
  · intro x y
    by_cases hx : x.1 ∈ I <;> by_cases hy : y.1 ∈ I
    · simp only [eCore, Equiv.coe_fn_mk, fwdC, dif_pos hx, dif_pos hy]
      exact hAdj_I x.1 hx y.1 hy
    · have hyS : y.1 ∈ coreVerts T \ I := Finset.mem_sdiff.mpr ⟨y.2, hy⟩
      let py := cPar y.1 hyS
      have hfy_cl : (fwdC y).1 ∈ cLeaves' py (weight T y.1) := by
        simp only [fwdC, dif_neg hy]
        exact (eCL py (weight T y.1) (hcPar_I y.1 hyS) (hcPar_notA y.1 hyS) _).2
      obtain ⟨hfyS, hfy_adj, _⟩ := Finset.mem_filter.mp hfy_cl
      simp only [eCore, Equiv.coe_fn_mk, show (fwdC x).1 = φ x.1 by simp [fwdC, hx]]
      constructor
      · intro hadj
        have hEq : x.1 = py := hcPar_uniq y.1 hyS x.1 hx hadj.symm
        rw [hEq]; exact hfy_adj.symm
      · intro hadj'
        have hEq : x.1 = cPar' (fwdC y).1 hfyS := hcPar'_uniq (fwdC y).1 hfyS x.1 hx hadj'.symm
        have hEq2 : py = cPar' (fwdC y).1 hfyS := hcPar'_uniq (fwdC y).1 hfyS py (hcPar_I y.1 hyS) hfy_adj
        rw [hEq, ← hEq2]
        exact (hcPar_adj y.1 hyS).symm
    · have hxS : x.1 ∈ coreVerts T \ I := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
      let px := cPar x.1 hxS
      have hfx_cl : (fwdC x).1 ∈ cLeaves' px (weight T x.1) := by
        simp only [fwdC, dif_neg hx]
        exact (eCL px (weight T x.1) (hcPar_I x.1 hxS) (hcPar_notA x.1 hxS) _).2
      obtain ⟨hfxS, hfx_adj, _⟩ := Finset.mem_filter.mp hfx_cl
      simp only [eCore, Equiv.coe_fn_mk, show (fwdC y).1 = φ y.1 by simp [fwdC, hy]]
      constructor
      · intro hadj
        have hEq : y.1 = px := hcPar_uniq x.1 hxS y.1 hy hadj
        rw [hEq]; exact hfx_adj
      · intro hadj'
        have hEq : y.1 = cPar' (fwdC x).1 hfxS := hcPar'_uniq (fwdC x).1 hfxS y.1 hy hadj'
        have hEq2 : px = cPar' (fwdC x).1 hfxS := hcPar'_uniq (fwdC x).1 hfxS px (hcPar_I x.1 hxS) hfx_adj
        rw [hEq, ← hEq2]
        exact hcPar_adj x.1 hxS
    · have hxS : x.1 ∈ coreVerts T \ I := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
      have hyS : y.1 ∈ coreVerts T \ I := Finset.mem_sdiff.mpr ⟨y.2, hy⟩
      have hdx1 : coreDeg T x.1 = 1 := by
        have hpos := coreDeg_pos_of_card_ge_two hT hn (by omega) x.2
        have hlt : ¬ 2 ≤ coreDeg T x.1 := fun h => hx (Finset.mem_filter.mpr ⟨x.2, h⟩)
        omega
      have hdy1 : coreDeg T y.1 = 1 := by
        have hpos := coreDeg_pos_of_card_ge_two hT hn (by omega) y.2
        have hlt : ¬ 2 ≤ coreDeg T y.1 := fun h => hy (Finset.mem_filter.mpr ⟨y.2, h⟩)
        omega
      have hfxS : (fwdC x).1 ∈ coreVerts T' \ I' := by
        simp only [fwdC, dif_neg hx]
        exact (Finset.mem_filter.mp (eCL (cPar x.1 hxS) (weight T x.1) (hcPar_I x.1 hxS) (hcPar_notA x.1 hxS) _).2).1
      have hfyS : (fwdC y).1 ∈ coreVerts T' \ I' := by
        simp only [fwdC, dif_neg hy]
        exact (Finset.mem_filter.mp (eCL (cPar y.1 hyS) (weight T y.1) (hcPar_I y.1 hyS) (hcPar_notA y.1 hyS) _).2).1
      simp only [eCore, Equiv.coe_fn_mk]
      constructor
      · intro hadj; exact (not_adj_coreLeaves hT hn hC3 x.2 y.2 hadj hdx1 hdy1).elim
      · intro hadj'; exact (hno_ext' (fwdC x).1 hfxS (fwdC y).1 hfyS hadj').elim
  · intro x
    by_cases hx : x.1 ∈ I
    · simp only [eCore, Equiv.coe_fn_mk, fwdC, dif_pos hx]
      exact (hφ_wt x.1 hx).symm
    · have hxS : x.1 ∈ coreVerts T \ I := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
      simp only [eCore, Equiv.coe_fn_mk, fwdC, dif_neg hx]
      exact (Finset.mem_filter.mp (eCL (cPar x.1 hxS) (weight T x.1) (hcPar_I x.1 hxS) (hcPar_notA x.1 hxS) _).2).2.2.symm

end MultiIsoProper
end

theorem Conjectures.ChromaticTrees.MultiplicityIsolatedProperReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let IsMultiplicityIsolatedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    IsProperTree T ∧
    ∀ v : Fin n,
      (2 ≤ T.degree v ∧
       2 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card →
       ∀ w : Fin n, (2 ≤ T.degree w ∧ leafNeighborCount T w = leafNeighborCount T v → w = v))
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree → IsMultiplicityIsolatedProper T → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq leafNeighborCount IsProperTree IsMultiplicityIsolatedProper
    n m T T' hT hT' ⟨hProp, hIso⟩ hEq
  have hEng := Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine n m T T' hT hT'
  obtain ⟨rfl, hsub⟩ := hEng.1.mp hEq
  obtain ⟨_, _, _, _, _, _, hPropIff, hWtM⟩ := hEng.2 hEq
  exact MultiIsoProper.main_same_n hT hT' hProp (hPropIff.mp hProp) hIso (hWtM hProp) hsub
