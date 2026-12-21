import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Ring.Parity

namespace CayleyAssembly
open SimpleGraph

def HD {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsHamiltonianCycle) ∧
    (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
    (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)

def OK {A : Type} [AddCommGroup A] (S : Finset A) (k : ℕ) : Prop :=
  1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
    AddSubgroup.closure (S : Set A) = ⊤

variable {A : Type} [AddCommGroup A] {S : Finset A}

lemma edge (hz : (0 : A) ∉ S) (hs : ∀ s ∈ S, -s ∈ S) (x y : A) :
    (addCayley (S : Set A)).Adj x y ↔ -x + y ∈ S := by
  rw [addCayley_adj]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    · have eq : -x + y = -(-y + x) := by abel
      rw [eq]
      exact hs _ h
  · intro h
    exact ⟨fun e => hz (by simpa [e] using h), .inl h⟩

lemma linked (h : OK S 1) (x : A) :
    (addCayley (S : Set A)).Reachable x 0 := by
  have hm : x ∈ AddSubgroup.closure (S : Set A) := by rw [h.2.2.2.2]; trivial
  let G := addCayley (S : Set A)
  have go : ∀ y : A, G.Reachable y (y+x) := by
    induction hm using AddSubgroup.closure_induction with
    | mem a ha =>
      intro y
      exact ((edge h.2.1 h.2.2.1 y (y+a)).mpr (by simpa using ha)).reachable
    | zero => intro y; rw [add_zero]
    | add a b _ _ ih jh =>
      intro y
      rw [← add_assoc]
      exact (ih y).trans (jh _)
    | neg a _ ih =>
      intro y
      simpa using (ih (y + -a)).symm
  simpa using (go 0).symm

lemma single [Fintype A] [DecidableEq A] (h : OK S 1) :
    HD (addCayley (S : Set A)) 1 := by
  let G := addCayley (S : Set A)
  have deg (x : A) : (G.neighborSet x).ncard = 2 := by
    have eq : G.neighborSet x = (fun s => x+s) '' (S : Set A) := by
      ext y
      change G.Adj x y ↔ _
      unfold G
      rw [edge h.2.1 h.2.2.1]
      constructor
      · exact fun hy => ⟨-x+y,hy,by abel⟩
      · rintro ⟨s,hs,rfl⟩
        simpa using hs
    rw [eq,Set.ncard_image_of_injective _ (fun _ _ e => add_left_cancel e),
      Set.ncard_coe_finset,h.2.2.2.1]
  have cyc : G.IsCycles := fun {v} _ => deg v
  have ne : (G.neighborSet 0).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [deg]; decide)
  obtain ⟨p,hp,hv⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk 0) (v := 0) rfl ne
  have allv (x : A) : x ∈ p.support := by
    rw [← p.mem_verts_toSubgraph,hv,ConnectedComponent.mem_supp_iff,ConnectedComponent.eq]
    exact linked h x
  refine ⟨fun _ => 0, fun _ => p, fun _ =>
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp,allv⟩,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
  rintro ⟨x,y⟩ he
  have eq : p.toSubgraph.neighborSet x = G.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      (by rw [deg, hp.ncard_neighborSet_toSubgraph_eq_two (allv x)])
  refine ⟨0, Walk.adj_toSubgraph_iff_mem_edges.mp ?_⟩
  change y ∈ p.toSubgraph.neighborSet x
  rw [eq]
  exact he

lemma combine {V : Type} [DecidableEq V] {G H : SimpleGraph V} {k l : ℕ}
    (hd : ∀ e ∈ G.edgeSet, e ∉ H.edgeSet) (hg : HD G k) (hh : HD H l) :
    HD (G ⊔ H) (k+l) := by
  obtain ⟨u,p,hp,dp,cp⟩ := hg
  obtain ⟨v,q,hq,dq,cq⟩ := hh
  let J := G ⊔ H
  have eg (i : Fin k) : ∀ e ∈ (p i).edges, e ∈ J.edgeSet :=
    fun _ h => edgeSet_mono (show G ≤ J from le_sup_left) ((p i).edges_subset_edgeSet h)
  have eh (i : Fin l) : ∀ e ∈ (q i).edges, e ∈ J.edgeSet :=
    fun _ h => edgeSet_mono (show H ≤ J from le_sup_right) ((q i).edges_subset_edgeSet h)
  let C : Fin k ⊕ Fin l → Σ x, J.Walk x x :=
    Sum.elim (fun i => ⟨u i,(p i).transfer J (eg i)⟩)
      (fun i => ⟨v i,(q i).transfer J (eh i)⟩)
  have le (i : Fin k) : (C (.inl i)).2.edges = (p i).edges := Walk.edges_transfer _ _
  have re (i : Fin l) : (C (.inr i)).2.edges = (q i).edges := Walk.edges_transfer _ _
  have hc (i : Fin k ⊕ Fin l) : (C i).2.IsHamiltonianCycle := by
    cases i with
    | inl i => exact (Walk.isHamiltonianCycle_transfer (eg i)).mpr (hp i)
    | inr i => exact (Walk.isHamiltonianCycle_transfer (eh i)).mpr (hq i)
  have dis (i j : Fin k ⊕ Fin l) (hne : i ≠ j) (e : Sym2 V)
      (a : e ∈ (C i).2.edges) (b : e ∈ (C j).2.edges) : False := by
    cases i <;> cases j <;> simp only [le,re] at a b
    · exact dp _ _ (fun h => hne (congrArg Sum.inl h)) _ a b
    · exact hd _ (Walk.edges_subset_edgeSet _ a) (Walk.edges_subset_edgeSet _ b)
    · exact hd _ (Walk.edges_subset_edgeSet _ b) (Walk.edges_subset_edgeSet _ a)
    · exact dq _ _ (fun h => hne (congrArg Sum.inr h)) _ a b
  let E : Fin (k+l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm
  refine ⟨fun i => (C (E i)).1,fun i => (C (E i)).2,fun i => hc _,
    fun i j h => dis _ _ (fun e => h (E.injective e)),?_⟩
  intro e he
  rw [edgeSet_sup] at he
  rcases he with h|h
  · obtain ⟨i,hi⟩ := cp _ h
    refine ⟨E.symm (.inl i),?_⟩
    change e ∈ (C (E (E.symm (.inl i)))).2.edges
    rw [E.apply_symm_apply, le]
    exact hi
  · obtain ⟨i,hi⟩ := cq _ h
    refine ⟨E.symm (.inr i),?_⟩
    change e ∈ (C (E (E.symm (.inr i)))).2.edges
    rw [E.apply_symm_apply, re]
    exact hi

lemma joinGen [DecidableEq A] (S T : Finset A) (k l : ℕ)
    (hd : Disjoint S T) (hs : (0:A) ∉ S) (ht : (0:A) ∉ T)
    (hS : ∀ s ∈ S, -s ∈ S) (hT : ∀ s ∈ T, -s ∈ T)
    (p : HD (addCayley (S : Set A)) k) (q : HD (addCayley (T : Set A)) l) :
    HD (addCayley (↑(S ∪ T) : Set A)) (k+l) := by
  rw [Finset.coe_union,addCayley_union]
  refine combine ?_ p q
  rintro ⟨x,y⟩ a b
  exact Finset.disjoint_left.mp hd ((edge hs hS x y).mp a) ((edge ht hT x y).mp b)

lemma carry {B : Type} [AddCommGroup B] [DecidableEq A] [DecidableEq B]
    (e : A ≃+ B) (S : Finset A) (k : ℕ) (h : HD (addCayley (S : Set A)) k) :
    HD (addCayley (↑(S.map e.toEquiv.toEmbedding) : Set B)) k := by
  let G := addCayley (S : Set A)
  let H := addCayley (↑(S.map e.toEquiv.toEmbedding) : Set B)
  have adj (x y : A) : G.Adj x y ↔ H.Adj (e x) (e y) := by
    have mem (z : A) : e z ∈ S.map e.toEquiv.toEmbedding ↔ z ∈ S :=
      Finset.mem_map' e.toEquiv.toEmbedding
    unfold G H
    rw [addCayley_adj,addCayley_adj,← map_neg,← map_neg,← map_add,← map_add]
    simp only [Finset.mem_coe,mem,ne_eq,e.injective.eq_iff]
  let f : G →g H := ⟨e,fun {x y} => (adj x y).mp⟩
  obtain ⟨u,p,hp,dp,cp⟩ := h
  refine ⟨fun i => e (u i),fun i => (p i).map f,fun i =>
    Walk.IsHamiltonianCycle.map (f := f) e.bijective (hp i),?_,?_⟩
  · intro i j hne z hz hz'
    rw [Walk.edges_map,List.mem_map] at hz hz'
    obtain ⟨a,ha,rfl⟩ := hz
    obtain ⟨b,hb,hba⟩ := hz'
    have eq : b = a := Sym2.map.injective (f := e) e.injective hba
    exact dp i j hne _ ha (eq ▸ hb)
  · rintro ⟨x,y⟩ hxy
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨i,hi⟩ := cp s(a,b) ((adj a b).mpr hxy)
    refine ⟨i,?_⟩
    rw [Walk.edges_map,List.mem_map]
    exact ⟨_,hi,rfl⟩

end CayleyAssembly

open CayleyAssembly

theorem Conjectures.AbelianCayleyHamilton.LosslessAssembly : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  let P_A2 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    IsValidCayleyGen S 2 → HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 2
  let P_A4 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    Odd (Fintype.card A) → IsValidCayleyGen S 3 →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3
  let P_B0 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    IsValidCayleyGen S k → HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_B1 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    Even (Fintype.card A) → IsValidCayleyGen S 3 →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3
  let P_B2 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    4 ≤ k → Odd (Fintype.card A) → IsValidCayleyGen S k →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_EvenCore : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    4 ≤ k → Even (Fintype.card A) → IsValidCayleyGen S k →
    (¬ ∃ (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ IsValidCayleyGen S₁ k₁ ∧ IsValidCayleyGen S₂ k₂) →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  exact
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      IsValidCayleyGen S 1 → HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 1) ∧
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
        (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
      Disjoint S₁ S₂ → (0 : A) ∉ S₁ → (0 : A) ∉ S₂ →
      (∀ s ∈ S₁, -s ∈ S₁) → (∀ s ∈ S₂, -s ∈ S₂) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S₁ : Set A)) k₁ →
      HasHamiltonDecomp (SimpleGraph.addCayley (S₂ : Set A)) k₂ →
      HasHamiltonDecomp (SimpleGraph.addCayley ((S₁ ∪ S₂ : Finset A) : Set A)) (k₁ + k₂)) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
        [DecidableEq A] [DecidableEq B] (e : A ≃+ B) (S : Finset A) (k : ℕ),
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k →
      HasHamiltonDecomp (SimpleGraph.addCayley ((S.map e.toEquiv.toEmbedding : Finset B) : Set B)) k) ∧
    (P_A4 → P_B1 →
      ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
        IsValidCayleyGen S 3 → HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3) ∧
    (P_A2 → P_A4 → P_B2 →
      ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
        Odd (Fintype.card A) → IsValidCayleyGen S k →
        HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) ∧
    (P_A2 → P_A4 → P_B1 → P_B2 → P_EvenCore → P_B0)) := by
  refine ⟨fun _ _ _ _ _ h => single h, fun _ _ _ _ => joinGen,
    fun _ _ _ _ _ _ _ _ => carry, ?_, ?_, ?_⟩
  · intro ho he A _ _ _ S hs
    rcases Nat.even_or_odd (Fintype.card A) with h|h
    · exact he A S h hs
    · exact ho A S h hs
  · intro h2 h3 hb A _ _ _ S k ho hs
    change OK S k at hs
    have hk := hs.1
    by_cases h : 4 ≤ k
    · exact hb A S k h ho hs
    have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl|rfl|rfl
    · exact single hs
    · exact h2 A S hs
    · exact h3 A S ho hs
  · intro h2 h3 he hb hc A _ _ _ S k hs
    change OK S k at hs
    change HD (SimpleGraph.addCayley (S : Set A)) k
    induction k using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      have hk := hs.1
      by_cases h : 4 ≤ k
      · rcases Nat.even_or_odd (Fintype.card A) with hA|hA
        · by_cases part : ∃ (T U : Finset A) (a b : ℕ),
            Disjoint T U ∧ T ∪ U = S ∧ OK T a ∧ OK U b
          · obtain ⟨T,U,a,b,hd,rfl,ht,hu⟩ := part
            have e := hs.2.2.2.1
            rw [Finset.card_union_of_disjoint hd,ht.2.2.2.1,hu.2.2.2.1] at e
            have ha := ht.1
            have hb' := hu.1
            have eq : k = a+b := by omega
            rw [eq]
            exact joinGen T U a b hd ht.2.1 hu.2.1 ht.2.2.1 hu.2.2.1
              (ih a (by omega) T ht) (ih b (by omega) U hu)
          · exact hc A S k h hA hs part
        · exact hb A S k h hA hs
      have e : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases e with rfl|rfl|rfl
      · exact single hs
      · exact h2 A S hs
      · rcases Nat.even_or_odd (Fintype.card A) with hA|hA
        · exact he A S hA hs
        · exact h3 A S hA hs
