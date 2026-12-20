import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Extension
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Legal

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def priv (G : Fa) (x : Bl) : Fa :=
  Wins.filter fun S => x ⊆ S ∧ ∀ y ∈ pack G X, y ⊆ S → y = x

def risk (G Y : Fa) : Fa :=
  Wins.filter fun S => ¬ ((pack G (X \ Y)).filter fun y => y ⊆ S).Nonempty

theorem window_base {s : Bool} {a d e : Pt} {x y : Bl}
    (hx : x ∈ group s a) (hd : d ∈ side s) (he : e ∈ side s)
    (hud : unmarked d) (hue : unmarked e)
    (hy : y ∈ Base) (hs : y ⊆ insert e (insert d x)) :
    y ∈ (side s).powersetCard 3 ∧ ¬ markedPair y := by
  obtain ⟨_,_,ha,hq⟩ := in_group hx
  have hy' : y ∈ (side s).powersetCard 3 := by
    rw [base_side s,mem_union] at hy
    rcases hy with h|h
    · exact h
    obtain ⟨ho,h3⟩ := mem_powersetCard.mp h
    have sub : y ⊆ x.erase a := by
      intro z hz
      have hz' := ho hz
      have hzS := hs hz
      simp only [mem_insert] at hzS
      rcases hzS with rfl|rfl|hzX
      · exact (side_excl he hz').elim
      · exact (side_excl hd hz').elim
      · exact mem_erase.mpr ⟨fun h' => side_excl ha (h' ▸ hz'),hzX⟩
    have hc := card_le_card sub
    rw [h3,(mem_powersetCard.mp hq).2] at hc
    omega
  have onlyA : ∀ z ∈ y, idx z ∈ marks → z = a := by
    intro z hz hm
    have hzs := (mem_powersetCard.mp hy').1 hz
    have hzS := hs hz
    simp only [mem_insert] at hzS
    rcases hzS with h|h|hzX
    · exact (hue (h ▸ hm)).elim
    · exact (hud (h ▸ hm)).elim
    · have eq := (mem_filter.mp hx).2
      exact mem_singleton.mp (eq ▸ (show z ∈ x ∩ side s from mem_inter.mpr ⟨hzX,hzs⟩))
  refine ⟨hy',?_⟩
  rintro ⟨u,hu,v,hv,hne,hmu,hmv⟩
  exact hne ((onlyA u hu hmu).trans (onlyA v hv hmv).symm)

theorem new_window {s : Bool} {H G : Fa} (g : Good s H) (inc : H ⊆ G)
    {a : Pt} {x : Bl} (hx : x ∈ group s a) (D : Bl) (hD : D.card ≤ 8) (hxD : x ⊆ D) :
    ∃ S ∈ priv G x, ¬ S ⊆ D := by
  have hxX := (in_group hx).1
  obtain ⟨d,hd,e,he,hnd,hne,hud,hue,unique⟩ := extend s (mem_sdiff.mp hxX).1 D hxD hD
  have hd' : d ∉ x := fun h => hnd (hxD h)
  have he' : e ∉ insert d x := fun h => hne (insert_subset_insert d hxD h)
  refine ⟨insert e (insert d x),mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
    (subset_insert _ _).trans (subset_insert _ _),?_⟩,
    fun h => hnd (h (mem_insert_of_mem (mem_insert_self _ _)))⟩
  · rw [card_insert_of_notMem he',card_insert_of_notMem hd',X_card hxX]
  · intro y hy hs
    rcases mem_union.mp hy with h|h
    · obtain ⟨hb,hn⟩ := mem_sdiff.mp h
      obtain ⟨hm,hno⟩ := window_base hx hd he hud hue hb hs
      have hyC : y ∉ C := by
        intro hc
        have hyx := unique y hc hs
        exact (mem_sdiff.mp hxX).2 (hyx ▸ hb)
      exact (hn (inc (g.keep y (mem_sdiff.mpr ⟨hm,hyC⟩) hno))).elim
    · exact unique y (mem_sdiff.mp h).1 hs

theorem two_priv {s : Bool} {H G : Fa} (g : Good s H) (inc : H ⊆ G)
    {x : Bl} (hx : x ∈ pool s) : 2 ≤ (priv G x).card := by
  rw [pool,cross,mem_biUnion] at hx
  obtain ⟨a,_,h⟩ := hx
  obtain ⟨S,hS,_⟩ := new_window g inc h x (by rw [X_card (in_group h).1]; decide) (Subset.refl _)
  obtain ⟨hw,hs,_⟩ := mem_filter.mp hS
  obtain ⟨T,hT,hn⟩ := new_window g inc h S (by rw [(mem_powersetCard.mp hw).2]; decide) hs
  have hne : T ≠ S := fun e => hn e.subset
  exact (card_pair hne).symm.le.trans (card_le_card (insert_subset hT (singleton_subset_iff.mpr hS)))

theorem every_two {H J : Fa} (g : Good true H) (j : Good false J) (x : Bl) (hx : x ∈ X) :
    2 ≤ (priv (H ∪ J) x).card := by
  rw [← pools true,mem_union] at hx
  rcases hx with h|h
  · exact two_priv g subset_union_left h
  · exact two_priv j subset_union_right h

theorem priv_disjoint {G Y : Fa} (hy : Y ⊆ X) :
    (Y : Set Bl).PairwiseDisjoint (priv G) := by
  intro x _ y hy' hne
  apply disjoint_left.mpr
  intro S hx h
  have eq := (mem_filter.mp hx).2.2 y (mem_union_right _ (hy hy')) (mem_filter.mp h).2.1
  exact hne eq.symm

theorem priv_risk (G Y : Fa) (subY : Y ⊆ X) : Y.biUnion (priv G) ⊆ risk G Y := by
  intro S hS
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hS
  obtain ⟨hw,_,hu⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hw,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨hm,hyS⟩ := mem_filter.mp hy
  have sub : pack G (X \ Y) ⊆ pack G X := union_subset_union (Subset.refl _) sdiff_subset
  have eq := hu y (sub hm) hyS
  rcases mem_union.mp hm with h'|h'
  · have hxX : x ∈ X := subY hx
    exact (mem_sdiff.mp hxX).2 (eq ▸ (mem_sdiff.mp h').1)
  · exact (mem_sdiff.mp h').2 (eq.symm ▸ hx)

theorem pressure {H J : Fa} (g : Good true H) (j : Good false J) :
    ∀ Y ⊆ X, Y.Nonempty → Y.card < (risk (H ∪ J) Y).card := by
  intro Y hy hn
  have le := sum_le_sum (s := Y) (fun x hx => every_two g j x (hy hx))
  rw [sum_const, smul_eq_mul,← card_biUnion (priv_disjoint hy)] at le
  have h := le.trans (card_le_card (priv_risk (H ∪ J) Y hy))
  have hp := card_pos.mpr hn
  omega

end
end ScarLift
