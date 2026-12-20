import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Basic

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

theorem through_pair {s : Bool} {H : Fa} (sub : H ⊆ (side s).powersetCard 3)
    (a b : Pt) (hne : b ≠ a) :
    ((H.filter fun h => a ∈ h).filter fun h => b ∈ h).card ≤ N := by
  refine le_trans ?_ (side_card s).le
  apply card_le_card_of_surjOn (fun z => ({a,b,z} : Bl))
  intro h hh
  obtain ⟨hh',hb⟩ := mem_filter.mp hh
  obtain ⟨hhH,ha⟩ := mem_filter.mp hh'
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (sub hhH)
  have h1 : ((h.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hb⟩),card_erase_of_mem ha,hc]
  obtain ⟨z,hz⟩ := card_eq_one.mp h1
  have he : ({a,b,z} : Bl) = h := by
    rw [← hz,insert_erase (mem_erase.mpr ⟨hne,hb⟩),insert_erase ha]
  exact ⟨z,hs (he ▸ (by simp : z ∈ ({a,b,z} : Bl))),he⟩

theorem other_vertices {s : Bool} {H : Fa} (sub : H ⊆ (side s).powersetCard 3)
    (a : Pt) (T : Bl) :
    ((H.filter fun h => a ∈ h).filter fun h => ∃ b ∈ T, b ≠ a ∧ b ∈ h).card ≤ T.card*N := by
  let F := fun b => (H.filter fun h => a ∈ h).filter fun h => b ∈ h
  have inc : ((H.filter fun h => a ∈ h).filter fun h => ∃ b ∈ T, b ≠ a ∧ b ∈ h) ⊆
      (T.erase a).biUnion F := by
    intro h hh
    obtain ⟨hh',b,hb,hn,hbh⟩ := mem_filter.mp hh
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hn,hb⟩,mem_filter.mpr ⟨hh',hbh⟩⟩
  exact (card_le_card inc).trans ((card_biUnion_le_card_mul _ F N
    (fun b hb => through_pair sub a b (mem_erase.mp hb).1)).trans
    (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))))

theorem eligible_upper (s : Bool) (a : Pt) :
    deg (eligible s) a ≤ (N/100)*N := by
  have h := other_vertices (show raw s ⊆ (side s).powersetCard 3 from sdiff_subset) a (mark s)
  rw [mark_card] at h
  refine le_trans (card_le_card ?_) h
  intro x hx
  obtain ⟨he,ha⟩ := mem_filter.mp hx
  obtain ⟨hr,p,hp,q,hq,hpq,hm,hn⟩ := mem_filter.mp he
  have sub := (mem_powersetCard.mp (mem_sdiff.mp hr).1).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hr,ha⟩,?_⟩
  by_cases e : q = a
  · exact ⟨p,mem_filter.mpr ⟨sub hp,hm⟩,fun h => hpq (h.trans e.symm),hp⟩
  · exact ⟨q,mem_filter.mpr ⟨sub hq,hn⟩,e,hq⟩

theorem incidence_bound {s : Bool} {H : Fa} (sub : H ⊆ (side s).powersetCard 3)
    (T : Bl) :
    (∑ a ∈ T, deg H a) ≤ 3*H.card := by
  rw [inc_sum]
  calc
    _ ≤ ∑ _h ∈ H, 3 := sum_le_sum fun h hh =>
      (card_le_card inter_subset_left).trans (mem_powersetCard.mp (sub hh)).2.le
    _ = _ := by rw [sum_const, smul_eq_mul,mul_comm]

end
end ScarLift
