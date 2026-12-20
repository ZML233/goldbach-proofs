import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Extension
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Incidence

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def wide (G : Fa) (x D : Bl) (c : Pt) : Prop :=
  D ∈ (side true).powersetCard 4 ∧ c ∈ side false ∧ D.powersetCard 3 ⊆ G ∧
    X.filter (fun y => y ⊆ insert c D) = {x}

theorem zero_color {a b : Pt} (ha : cls a = 0) (hb : cls b = 0) : color a b = true := by
  have h := color_valid a b
  rw [ha,hb,show colors 0 0 = [true] by decide] at h
  exact List.mem_singleton.mp h

theorem zero_group (a b c : Pt) (ha : a ∈ side true) (hb : b ∈ side true)
    (hc : c ∈ side false) (hab : b ≠ a) (ua : cls a = 0) (ub : cls b = 0) (uc : cls c = 0) :
    ({c,a,b} : Bl) ∈ group false c := by
  have hca : c ≠ a := fun h => side_excl ha (h ▸ hc)
  have hcb : c ≠ b := fun h => side_excl hb (h ▸ hc)
  apply group_link hc
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),
    card_pair hab.symm⟩,?_⟩
  rw [C_mem,mixed3 color color_sym c a b hca hcb hab.symm,corr_special,ua,ub,uc,
    zero_color uc ua,zero_color uc ub,zero_color ua ub]
  have hn : ({0,0,0} : Finset Cls) ≠ {0,1,2} := by decide
  simp only [card_insert_of_notMem (show c ∉ ({a,b} : Bl) by simp [hca,hcb]),
    card_pair hab.symm,hn]
  decide

theorem wide_base :
    ∃ a ∈ side true, ∃ b ∈ side true, ∃ c ∈ side false,
    b ≠ a ∧ unmarked a ∧ unmarked b ∧ ({c,a,b} : Bl) ∈ group false c := by
  obtain ⟨a,ha,hca,hua,_⟩ := fresh_class true 0 ∅ (by simp)
  obtain ⟨b,hb,hcb,hub,hnb⟩ := fresh_class true 0 {a} (by simp)
  obtain ⟨c,hc,hcc,_,_⟩ := fresh_class false 0 ∅ (by simp)
  have hab : b ≠ a := fun h => hnb (mem_singleton.mpr h)
  exact ⟨a,ha,b,hb,c,hc,hab,hua,hub,zero_group a b c ha hb hc hab hca hcb hcc⟩

set_option maxHeartbeats 1000000 in
theorem witness {H : Fa} (g : Good true H) :
    (∃ x D c, wide H x D c) ∧ (∃ x ∈ pool false, x ∈ neigh H) := by
  obtain ⟨a,ha,b,hb,c,hc,hba,hua,hub,hx⟩ := wide_base
  let x : Bl := {c,a,b}
  have hxX : x ∈ X := (in_group hx).1
  have hx3 := X_card hxX
  obtain ⟨d,hd,e,he,hnd,hne,hud,hue,unique⟩ :=
    extend true (mem_sdiff.mp hxX).1 x (Subset.refl _) (by omega)
  let D : Bl := {e,d,a,b}
  have sub : D ⊆ side true := insert_subset he (insert_subset hd (insert_subset ha
    (singleton_subset_iff.mpr hb)))
  have un : ∀ z ∈ D, unmarked z := by
    intro z hz
    simp only [D,mem_insert,mem_singleton] at hz
    rcases hz with h|h|h|h
    · rw [h]; exact hue
    · rw [h]; exact hud
    · rw [h]; exact hua
    · rw [h]; exact hub
  have eq : insert c D = insert e (insert d x) := by
    unfold D x
    rw [insert_comm c e,insert_comm c d]
  have hnd' : d ∉ ({a,b} : Bl) := fun h => hnd (mem_insert_of_mem h)
  have hne' : e ∉ ({d,a,b} : Bl) := fun h => hne (insert_subset_insert d (subset_insert _ _) h)
  have hcD : c ∉ D := fun h => side_excl (sub h) hc
  have all : D.powersetCard 3 ⊆ H := by
    intro y hy
    obtain ⟨hyD,hy3⟩ := mem_powersetCard.mp hy
    apply g.keep
    · refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hyD.trans sub,hy3⟩,?_⟩
      intro hyC
      have heq := unique y hyC (by rw [← eq]; exact hyD.trans (subset_insert _ _))
      exact hcD (hyD (heq.symm ▸ (show c ∈ x from mem_insert_self _ _)))
    · rintro ⟨z,hz,_,_,_,hm,_⟩
      exact un z (hyD hz) hm
  constructor
  · refine ⟨x,D,c,mem_powersetCard.mpr ⟨sub,?_⟩,hc,all,?_⟩
    · unfold D
      rw [card_insert_of_notMem hne',card_insert_of_notMem hnd',card_pair hba.symm]
    · ext y
      rw [mem_filter,mem_singleton,eq]
      refine ⟨fun h => unique y (mem_sdiff.mp h.1).1 h.2,?_⟩
      rintro rfl
      exact ⟨hxX,(subset_insert _ _).trans (subset_insert _ _)⟩
  · have hh : ({d,a,b} : Bl) ∈ H := all (mem_powersetCard.mpr
      ⟨subset_insert _ _,by rw [card_insert_of_notMem hnd',card_pair hba.symm]⟩)
    refine ⟨x,?_,?_⟩
    · rw [pool,cross,mem_biUnion]
      exact ⟨c,hc,hx⟩
    · rw [neigh,mem_biUnion]
      refine ⟨{d,a,b},hh,mem_union_left _ (mem_filter.mpr ⟨hxX,c,?_,{a,b},
        mem_powersetCard.mpr ⟨subset_insert _ _,card_pair hba.symm⟩,rfl⟩)⟩
      rw [opp_eq (g.internal hh)]
      exact hc

theorem wide_union {H J : Fa} {x D : Bl} {c : Pt} (h : wide H x D c) : wide (H ∪ J) x D c :=
  ⟨h.1,h.2.1,h.2.2.1.trans subset_union_left,h.2.2.2⟩

end
end ScarLift
