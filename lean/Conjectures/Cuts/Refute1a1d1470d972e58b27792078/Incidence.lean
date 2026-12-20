import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Expansion

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def opp (h : Bl) : Bl := if h ⊆ side true then side false else side true
def adj (h : Bl) : Fa :=
  (X.filter fun x => ∃ b ∈ opp h, ∃ p ∈ h.powersetCard 2, x = insert b p) ∪
  (X.filter fun x => ∃ a ∈ h, ∃ q ∈ (opp h).powersetCard 2, x = insert a q)
def neigh (D : Fa) : Fa := D.biUnion adj
def loadSide (s : Bool) (D : Fa) : Fa := cross s (vertices D)

theorem opp_eq {s : Bool} {h : Bl} (hh : h ∈ (side s).powersetCard 3) :
    opp h = side (!s) := by
  unfold opp
  cases s
  · have hn : ¬h ⊆ side true := fun hs =>
      disjoint_left.mp (side3_disj false) hh (mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp hh).2⟩)
    rw [ite_eq_right hn,Bool.not_false]
  · rw [ite_eq_left (mem_powersetCard.mp hh).1,Bool.not_true]

theorem side_inside {s : Bool} {D : Fa} (sub : D ⊆ (side s).powersetCard 3) :
    loadSide s D ⊆ neigh D := by
  intro x hx
  rw [loadSide,cross,mem_biUnion] at hx
  obtain ⟨a,ha,hx'⟩ := hx
  obtain ⟨h,hh,hah⟩ := mem_vertices.mp ha
  obtain ⟨hxX,haX,_,he⟩ := in_group hx'
  rw [neigh,mem_biUnion]
  refine ⟨h,hh,mem_union_right _ (mem_filter.mpr ⟨hxX,a,hah,x.erase a,?_,(insert_erase haX).symm⟩)⟩
  rwa [opp_eq (sub hh)]

theorem neigh_mono {D E : Fa} (h : D ⊆ E) : neigh D ⊆ neigh E := by
  intro x hx
  rw [neigh,mem_biUnion] at *
  obtain ⟨a,ha,hx'⟩ := hx
  exact ⟨a,h ha,hx'⟩

theorem neigh_sub (D : Fa) : neigh D ⊆ X := by
  intro x hx
  obtain ⟨h,_,hh⟩ := mem_biUnion.mp hx
  rcases mem_union.mp hh with h'|h' <;> exact (mem_filter.mp h').1

theorem load_full {s : Bool} {H : Fa} (g : Good s H) : loadSide s H = pool s := by
  rw [loadSide,vertices_full g,pool]

theorem neigh_full {H J : Fa} (g : Good true H) (j : Good false J) :
    neigh (H ∪ J) = X := by
  apply Subset.antisymm (neigh_sub _)
  have h : pool true ⊆ neigh (H ∪ J) := by
    rw [← load_full g]
    exact (side_inside g.internal).trans (neigh_mono subset_union_left)
  have k : pool false ⊆ neigh (H ∪ J) := by
    rw [← load_full j]
    exact (side_inside j.internal).trans (neigh_mono subset_union_right)
  exact (pools true) ▸ union_subset h k

theorem load_less {s : Bool} {H D : Fa} (g : Good s H) (sub : D ⊆ H)
    (hne : D.Nonempty) (hn : vertices D ≠ side s) : D.card < (loadSide s D).card := by
  rcases le_or_gt (5*(vertices D).card) (4*N) with h|h
  · exact small_expansion (sub.trans g.internal) hne h
  · exact large_expansion g sub hn h

theorem load_bound {s : Bool} {H D : Fa} (g : Good s H) (sub : D ⊆ H)
    (hne : D ≠ H) : D.card ≤ (loadSide s D).card ∧
      (s = false → D.Nonempty → D.card < (loadSide s D).card) := by
  rcases D.eq_empty_or_nonempty with rfl|h
  · exact ⟨by simp,fun _ h => (not_nonempty_empty h).elim⟩
  by_cases e : vertices D = side s
  · have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hne⟩)
    rw [g.count] at hc
    rw [loadSide,e,← pool,pool_card]
    have hu : unit s ≤ 1 := by cases s <;> decide
    refine ⟨by omega,fun hs _ => ?_⟩
    rw [hs] at hc ⊢
    simpa only [unit,Bool.false_eq_true,ite_false,Nat.add_zero] using hc
  · exact ⟨(load_less g sub h e).le,fun _ _ => load_less g sub h e⟩

theorem load_disjoint {D E : Fa} (d : D ⊆ (side true).powersetCard 3)
    (e : E ⊆ (side false).powersetCard 3) :
    Disjoint (loadSide true D) (loadSide false E) :=
  Disjoint.mono (cross_sub (vertices_sub d)) (cross_sub (vertices_sub e)) (pool_disj true)

theorem side_sum {D E : Fa} (d : D ⊆ (side true).powersetCard 3)
    (e : E ⊆ (side false).powersetCard 3) :
    (loadSide true D).card + (loadSide false E).card ≤ (neigh (D ∪ E)).card := by
  rw [← card_union_of_disjoint (load_disjoint d e)]
  exact card_le_card (union_subset ((side_inside d).trans (neigh_mono subset_union_left))
    ((side_inside e).trans (neigh_mono subset_union_right)))

theorem good_disj {H J : Fa} (g : Good true H) (j : Good false J) : Disjoint H J :=
  Disjoint.mono g.internal j.internal (side3_disj true)

theorem good_count {H J : Fa} (g : Good true H) (j : Good false J) :
    (H ∪ J).card = X.card + 1 := by
  rw [card_union_of_disjoint (good_disj g j),g.count,j.count,X_count]
  have u : unit true = 1 := rfl
  have v : unit false = 0 := rfl
  omega

theorem halls {H J : Fa} (g : Good true H) (j : Good false J)
    (bonus : ∃ x ∈ pool false, x ∈ neigh H) :
    ∀ D ⊆ H ∪ J, D ≠ H ∪ J → D.card ≤ (neigh D).card := by
  intro D sub hn
  let E := D ∩ H
  let F := D ∩ J
  have ed : E ⊆ H := inter_subset_right
  have fd : F ⊆ J := inter_subset_right
  have eq : D = E ∪ F := by
    unfold E F
    rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
  have fsub := fd.trans j.internal
  have esub := ed.trans g.internal
  have le := side_sum esub fsub
  rw [eq,card_union_of_disjoint (Disjoint.mono ed fd (good_disj g j))]
  by_cases he : E = H
  · have hf : F ≠ J := fun h => hn (eq.trans (by rw [he,h]))
    rw [he] at le ⊢
    rw [load_full g,pool_card] at le
    have hc := g.count
    have hu : unit true = 1 := rfl
    rcases F.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.add_zero,union_empty]
      obtain ⟨x,hx,ha⟩ := bonus
      have hx' : x ∉ pool true := fun h' => disjoint_left.mp (pool_disj true) h' hx
      have sub' : pool true ⊆ neigh H := by rw [← load_full g]; exact side_inside g.internal
      have ge := card_le_card (insert_subset ha sub')
      rw [card_insert_of_notMem hx',pool_card] at ge
      omega
    · have ht := (load_bound j fd hf).2 rfl h
      omega
  · have eh := (load_bound g ed he).1
    by_cases hf : F = J
    · rw [hf] at le ⊢
      rw [load_full j,pool_card] at le
      have hc := j.count
      have hu : unit false = 0 := rfl
      omega
    · exact (Nat.add_le_add eh (load_bound j fd hf).1).trans le

end
end ScarLift
