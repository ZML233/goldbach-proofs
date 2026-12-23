import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees
namespace LeafCyclePeel
open Finset SimpleGraph AntimagicCSE
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def leafEdge (e : Sym2 V) : Prop := ∃ z∈e,G.degree z=1

theorem leaf_neighbor_unique {x y z : V} (hx : G.degree x=1) (hy : G.Adj x y) (hz : G.Adj x z) : y=z := by
  obtain ⟨a,_,ha⟩:=degree_eq_one_iff_existsUnique_adj.mp hx
  exact (ha _ hy).trans (ha _ hz).symm

theorem leaf_sum (F : Sym2 V→ℕ) {x y : V} (hx : G.degree x=1) (hy : G.Adj x y) : vsum G F x=F s(x,y) := by
  classical
  rw [vsum_eq_sum_neighborFinset]
  have hs : G.neighborFinset x={y} := by
    ext z
    simp only [mem_neighborFinset,mem_singleton]
    exact ⟨fun h=>leaf_neighbor_unique G hx h hy,fun h=>h ▸ hy⟩
  rw [hs,sum_singleton]

theorem all_adjacent_of_leaf_neighbours (hc : G.Connected) (v : V)
    (h : ∀ z,G.Adj v z→G.degree z=1) (w : V) : w=v ∨ G.Adj v w := by
  have rr := (G.reachable_iff_reflTransGen v w).mp (hc.preconnected v w)
  induction rr with
  | refl => exact Or.inl rfl
  | @tail z b _ zb ih =>
    rcases ih with hz|hz
    · exact Or.inr (hz ▸ zb)
    · exact Or.inl (leaf_neighbor_unique G (h _ hz) zb hz.symm)

theorem no_two_leaf_ends (hc : G.Connected) (hsize : 3≤Fintype.card V)
    {a b : V} (ha : G.degree a=1) (hb : G.degree b=1) (edge : G.Adj a b) : False := by
  classical
  have hball v : v=a ∨ G.Adj a v := all_adjacent_of_leaf_neighbours G hc a (fun z hz=>by
    have e:=leaf_neighbor_unique G ha hz edge
    rw [e]; exact hb) v
  have un : (univ : Finset V) ⊆ {a,b} := by
    intro z _
    rcases hball z with h|h
    · simp [h]
    · simp [leaf_neighbor_unique G ha h edge]
  have bd:=Finset.card_le_card un
  have ab := edge.ne
  simp [ab] at bd
  omega

theorem leaf_leaf_separate (hcon : G.Connected) (hsize : 3≤Fintype.card V)
    (F : Sym2 V→ℕ) (hf : Set.InjOn F G.edgeSet)
    {a b : V} (ha : G.degree a=1) (hb : G.degree b=1)
    (e : vsum G F a=vsum G F b) : a=b := by
  obtain ⟨x,hx,_⟩:=degree_eq_one_iff_existsUnique_adj.mp ha
  obtain ⟨y,hy,_⟩:=degree_eq_one_iff_existsUnique_adj.mp hb
  rw [leaf_sum G F ha hx,leaf_sum G F hb hy] at e
  have e' : s(a,x)=s(b,y) := hf hx hy e
  rcases Sym2.eq_iff.mp e' with h|h
  · exact h.1
  · exact False.elim (no_two_leaf_ends G hcon hsize ha hb (h.2 ▸ hx))

theorem edge_lt_inner (F : Sym2 V→ℕ) (hp : ∀ e∈G.edgeSet,0<F e)
    {i w : V} (di : 2≤G.degree i) (h : G.Adj i w) : F s(i,w)<vsum G F i := by
  classical
  let e:=s(i,w)
  have hem : e∈G.incidenceFinset i := mem_incidenceFinset.mpr ((G.mem_incidenceSet i w).mpr h)
  have cc := G.card_incidenceFinset_eq_degree i
  have hn : ((G.incidenceFinset i).erase e).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_erase_of_mem hem,cc]
    omega
  obtain ⟨d,hd⟩:=hn
  have hdp:=hp d (mem_incidenceFinset.mp (mem_of_mem_erase hd)).1
  have le : F d ≤ ∑ j∈(G.incidenceFinset i).erase e,F j :=
    Finset.single_le_sum (fun a _ => Nat.zero_le (F a)) hd
  have sumEq := Finset.sum_erase_add (G.incidenceFinset i) F hem
  change F e < ∑ j∈G.incidenceFinset i,F j
  omega

theorem leaf_inner_separate (hc : G.Connected) (hsize : 3≤Fintype.card V)
    (F : Sym2 V→ℕ) (hp : ∀ e∈G.edgeSet,0<F e)
    (order : ∀ e∈G.edgeSet,∀ d∈G.edgeSet,leafEdge G e→¬leafEdge G d→ F e<F d)
    {v x : V} (dv : 2≤G.degree v) (dx : G.degree x=1) :
    vsum G F x < vsum G F v := by
  classical
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z,zadj,_⟩:=degree_eq_one_iff_existsUnique_adj.mp dx
  rw [leaf_sum G F dx zadj]
  by_cases hi : ∃ y,G.Adj v y ∧ 2≤G.degree y
  · obtain ⟨y,vy,dy⟩:=hi
    have vnl : ¬leafEdge G s(v,y) := by
      rintro ⟨t,ht,dt⟩
      rcases Sym2.mem_iff.mp ht with rfl|rfl <;> omega
    exact (order _ zadj _ vy ⟨x,by simp,dx⟩ vnl).trans (edge_lt_inner G F hp dv vy)
  · have near (y) (vy : G.Adj v y) : G.degree y=1 := by
      have hp' := hc.preconnected.degree_pos_of_nontrivial y
      have hno : ¬ 2≤G.degree y := fun h=>hi ⟨y,vy,h⟩
      omega
    obtain ex|vx:=all_adjacent_of_leaf_neighbours G hc v near x
    · subst x; omega
    have zz:=leaf_neighbor_unique G dx zadj vx.symm
    subst z
    rw [Sym2.eq_swap (a:=x) (b:=v)]
    exact edge_lt_inner G F hp dv vx

end
end LeafCyclePeel
