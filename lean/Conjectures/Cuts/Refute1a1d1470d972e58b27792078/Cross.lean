import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Basic

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def group (s : Bool) (a : Pt) : Fa := X.filter fun x => x ∩ side s = {a}
def cross (s : Bool) (T : Bl) : Fa := T.biUnion (group s)
def pool (s : Bool) : Fa := cross s (side s)

theorem split_eq (s : Bool) (x : Bl) : (x ∩ side s) ∪ (x ∩ side (!s)) = x := by
  rw [← inter_union_distrib_left,side_full,inter_univ]

theorem split_count (s : Bool) (x : Bl) : (x ∩ side s).card + (x ∩ side (!s)).card = x.card := by
  rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right
    (side_disj s)),split_eq]

theorem X_card {x : Bl} (hx : x ∈ X) : x.card = 3 := C_card (mem_sdiff.mp hx).1

theorem X_both (s : Bool) {x : Bl} (hx : x ∈ X) : (x ∩ side s).card < 3 := by
  by_contra! h
  have le : x ∩ side s ⊆ x := inter_subset_left
  have eq := eq_of_subset_of_card_le le ((X_card hx).le.trans h)
  have hs : x ⊆ side s := eq ▸ (show x ∩ side s ⊆ side s from inter_subset_right)
  exact (mem_sdiff.mp hx).2 (base_sub s (mem_powersetCard.mpr ⟨hs,X_card hx⟩))

theorem in_group {s : Bool} {x : Bl} {a : Pt} (h : x ∈ group s a) :
    x ∈ X ∧ a ∈ x ∧ a ∈ side s ∧ x.erase a ∈ (side (!s)).powersetCard 2 := by
  obtain ⟨hx,he⟩ := mem_filter.mp h
  have ha : a ∈ x ∩ side s := by rw [he]; exact mem_singleton_self _
  obtain ⟨haX,haS⟩ := mem_inter.mp ha
  refine ⟨hx,haX,haS,mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem haX,X_card hx]⟩⟩
  intro b hb
  obtain ⟨hne,hm⟩ := mem_erase.mp hb
  exact (side_cases s b).resolve_left fun h' =>
    hne (mem_singleton.mp (he ▸ (show b ∈ x ∩ side s from mem_inter.mpr ⟨hm,h'⟩)))

theorem single_inter {s : Bool} {a : Pt} {q : Bl} (ha : a ∈ side s) (hq : q ⊆ side (!s)) :
    insert a q ∩ side s = {a} := by
  ext z
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨h|h,hz⟩
    · exact h
    · exact (side_excl hz (hq h)).elim
  · rintro rfl
    exact ⟨.inl rfl,ha⟩

theorem group_link {s : Bool} {a : Pt} {q : Bl} (ha : a ∈ side s)
    (hq : q ∈ link (side (!s)) a) : insert a q ∈ group s a := by
  obtain ⟨hm,hc⟩ := mem_filter.mp hq
  obtain ⟨hs,h2⟩ := mem_powersetCard.mp hm
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,?_⟩,single_inter ha hs⟩
  rw [base_side s,mem_union]
  rintro (h|h)
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < q.card by omega)
    exact side_excl ((mem_powersetCard.mp h).1 (mem_insert_of_mem hb)) (hs hb)
  · exact side_excl ha ((mem_powersetCard.mp h).1 (mem_insert_self _ _))

theorem group_card (s : Bool) (a : Pt) (ha : a ∈ side s) : (group s a).card = rate s a := by
  apply card_bij (fun x _ => x.erase a)
  · intro x hx
    obtain ⟨hx',ha',_,he⟩ := in_group hx
    exact mem_filter.mpr ⟨he,by rw [insert_erase ha']; exact (mem_sdiff.mp hx').1⟩
  · intro x hx y hy h
    exact (insert_erase (in_group hx).2.1).symm.trans
      ((congrArg (insert a) h).trans (insert_erase (in_group hy).2.1))
  · intro q hq
    have hs := (mem_powersetCard.mp (mem_filter.mp hq).1).1
    exact ⟨insert a q,group_link ha hq,erase_insert fun h => side_excl ha (hs h)⟩

theorem cross_card {s : Bool} {T : Bl} (ht : T ⊆ side s) :
    (cross s T).card = ∑ a ∈ T, rate s a := by
  have hd : (T : Set Pt).PairwiseDisjoint (group s) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (singleton_inj.mp ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  rw [cross,card_biUnion hd]
  exact sum_congr rfl fun a ha => group_card s a (ht ha)

theorem pool_card (s : Bool) : (pool s).card = total s :=
  by rw [pool]; exact cross_card (Subset.refl (side s))

theorem pool_mem (s : Bool) (x : Bl) :
    x ∈ pool s ↔ x ∈ X ∧ (x ∩ side s).card = 1 := by
  rw [pool,cross,mem_biUnion]
  constructor
  · rintro ⟨a,_,ha⟩
    obtain ⟨hx,he⟩ := mem_filter.mp ha
    exact ⟨hx,by rw [he,card_singleton]⟩
  · rintro ⟨hx,h1⟩
    obtain ⟨a,he⟩ := card_eq_one.mp h1
    have hm : a ∈ x ∩ side s := by rw [he]; exact mem_singleton_self _
    exact ⟨a,(mem_inter.mp hm).2,mem_filter.mpr ⟨hx,he⟩⟩

set_option maxRecDepth 15000 in
theorem pool_disj (s : Bool) : Disjoint (pool s) (pool (!s)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hx',h1⟩ := (pool_mem s x).mp hx
  have h2 := ((pool_mem (!s) x).mp hy).2
  have eq := split_count s x
  rw [h1,h2,X_card hx'] at eq
  exact (by decide : (1 : ℕ) + 1 ≠ 3) eq

theorem pools (s : Bool) : pool s ∪ pool (!s) = X := by
  ext x
  rw [mem_union,pool_mem,pool_mem]
  refine ⟨fun h => h.elim And.left And.left, fun hx => ?_⟩
  have h1 := X_both s hx
  have h2 := X_both (!s) hx
  have e := split_count s x
  rw [X_card hx] at e
  exact (show (x ∩ side s).card = 1 ∨ (x ∩ side (!s)).card = 1 by omega).imp
    (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)

set_option maxRecDepth 15000 in
theorem X_count : X.card = total true + total false := by
  have h := card_union_of_disjoint (pool_disj true)
  rw [pools,pool_card,pool_card,Bool.not_true] at h
  exact h

set_option maxRecDepth 15000 in
theorem cross_sub {s : Bool} {T : Bl} (h : T ⊆ side s) : cross s T ⊆ pool s := by
  intro x hx
  rw [cross,mem_biUnion] at hx
  obtain ⟨a,ha,hx'⟩ := hx
  rw [pool,cross,mem_biUnion]
  exact ⟨a,h ha,hx'⟩

end
end ScarLift
