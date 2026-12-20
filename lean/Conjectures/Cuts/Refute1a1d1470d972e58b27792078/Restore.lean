import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Bounds
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Through

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

def choices (s : Bool) (a : Pt) (r : Bool) : Bl :=
  ((mark s).filter fun b => color a b = r).erase a

theorem choice_card (s : Bool) (a : Pt) (r : Bool) :
    N/1000 ≤ (choices s a r).card := by
  have e := card_filter_add_card_filter_not (s := mark s) (fun b => color a b = true)
  rw [mark_card, mark_red_card] at e
  have eq : ((mark s).filter fun b => ¬ color a b = true) =
      ((mark s).filter fun b => color a b = false) := by
    ext b
    simp
  rw [eq] at e
  have k := pred_card_le_card_erase (s := (mark s).filter fun b => color a b = r) (a := a)
  unfold choices
  cases r
  · split at e <;> unfold halfOrder K at * <;> simp only [N_eq] at * <;> omega
  · rw [mark_red_card] at k
    split at k <;> unfold halfOrder K at * <;> simp only [N_eq] at * <;> omega

theorem choice_props {s : Bool} {a b : Pt} {r : Bool} (hb : b ∈ choices s a r) :
    b ≠ a ∧ b ∈ side s ∧ idx b ∈ marks ∧ color a b = r := by
  obtain ⟨hn,hm⟩ := mem_erase.mp hb
  obtain ⟨hm,hc⟩ := mem_filter.mp hm
  exact ⟨hn,(mem_filter.mp hm).1,(mem_filter.mp hm).2,hc⟩

set_option maxRecDepth 15000 in
theorem eligible_lower (s : Bool) (a : Pt) (ha : a ∈ side s) :
    capacity ≤ deg (eligible s) a := by
  let P := choices s a true ×ˢ choices s a false
  have lo : capacity ≤ P.card := by
    rw [show P = _ from rfl, card_product]
    exact le_trans (by unfold capacity; rw [N_eq] : capacity ≤ N/1000*(N/1000))
      (Nat.mul_le_mul (choice_card s a true) (choice_card s a false))
  refine lo.trans (card_le_card_of_injOn (fun z => ({a,z.1,z.2} : Bl)) ?_ ?_)
  · rintro ⟨b,c⟩ h
    change (b,c) ∈ choices s a true ×ˢ choices s a false at h
    rw [mem_product] at h
    obtain ⟨hb,hc⟩ := h
    obtain ⟨hba,hbS,hbm,hr⟩ := choice_props hb
    obtain ⟨hca,hcS,hcm,hl⟩ := choice_props hc
    have hbc : b ≠ c := by
      intro h'
      exact Bool.noConfusion (hr.symm.trans ((congrArg (color a) h').trans hl))
    have mx : mixed color {a,b,c} :=
      ⟨a,by simp,b,by simp,c,by simp,hba.symm,hca.symm,hbc,hr,hl⟩
    have hrw : ({a,b,c} : Bl) ∈ raw s := by
      apply mem_sdiff.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,fun hh => ((C_mem _).mp hh).2 (.inl mx)⟩
      · exact insert_subset ha (insert_subset hbS (singleton_subset_iff.mpr hcS))
      · rw [card_insert_of_notMem (by simp [hba.symm,hca.symm]),card_pair hbc]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hrw,b,by simp,c,by simp,hbc,hbm,hcm⟩,by simp⟩
  · rintro ⟨b,c⟩ h ⟨d,e⟩ k he
    change (b,c) ∈ choices s a true ×ˢ choices s a false at h
    rw [mem_product] at h
    obtain ⟨hb,hc⟩ := h
    change (d,e) ∈ choices s a true ×ˢ choices s a false at k
    rw [mem_product] at k
    obtain ⟨hd,he'⟩ := k
    obtain ⟨hba,_,_,hr⟩ := choice_props hb
    obtain ⟨hca,_,_,hl⟩ := choice_props hc
    have hd' : color a d = true := (choice_props hd).2.2.2
    have he'' : color a e = false := (choice_props he').2.2.2
    change ({a,b,c} : Bl) = {a,d,e} at he
    have mb : b ∈ ({a,d,e} : Bl) := he ▸ (by simp : b ∈ ({a,b,c} : Bl))
    have mc : c ∈ ({a,d,e} : Bl) := he ▸ (by simp : c ∈ ({a,b,c} : Bl))
    simp only [mem_insert,mem_singleton] at mb mc
    have bd : b = d := by
      rcases mb with g|g|g
      · exact (hba g).elim
      · exact g
      · exact Bool.noConfusion (hr.symm.trans ((congrArg (color a) g).trans he''))
    have ce : c = e := by
      rcases mc with g|g|g
      · exact (hca g).elim
      · exact Bool.noConfusion (hl.symm.trans ((congrArg (color a) g).trans hd'))
      · exact g
    exact Prod.ext bd ce

theorem eligible_total (s : Bool) : N*capacity ≤ 3*(eligible s).card := by
  have lo := sum_le_sum (s := side s) (eligible_lower s)
  rw [sum_const,smul_eq_mul,side_card,deg_sum (show eligible s ⊆ (side s).powersetCard 3
    from (filter_subset _ _).trans sdiff_subset)] at lo
  exact lo

theorem seed (s : Bool) :
    ∃ R ⊆ eligible s, R.card ≤ N*price ∧ ∀ a ∈ side s, price ≤ deg R a := by
  have hex (a : Pt) (ha : a ∈ side s) :
      ∃ R ⊆ (eligible s).filter (fun h => a ∈ h), R.card = price :=
    exists_subset_card_eq ((show price ≤ capacity by unfold price capacity; rw [N_eq]; decide).trans (eligible_lower s a ha))
  choose! f hf hc using hex
  refine ⟨(side s).biUnion f,biUnion_subset.mpr (fun a ha =>
    (hf a ha).trans (filter_subset _ _)),?_,?_⟩
  · have h := card_biUnion_le_card_mul (side s) f price (fun a ha => (hc a ha).le)
    rwa [side_card] at h
  · intro a ha
    rw [← hc a ha]
    unfold deg
    apply card_le_card
    intro x hx
    have hx' := hf a ha hx
    rw [mem_filter] at hx' ⊢
    refine ⟨?_,hx'.2⟩
    rw [mem_biUnion]
    exact ⟨a,ha,hx⟩

structure Good (s : Bool) (H : Fa) : Prop where
  sub : H ⊆ raw s
  keep : ∀ h ∈ raw s, ¬ markedPair h → h ∈ H
  count : H.card = total s + unit s
  hefty : ∀ a ∈ side s, floorDeg ≤ deg H a
  budget : ∀ a ∈ side s, deg H a + rate s a ≤ (N-1).choose 2

theorem Good.internal {s : Bool} {H : Fa} (g : Good s H) : H ⊆ (side s).powersetCard 3 :=
  g.sub.trans sdiff_subset

theorem makeGood (s : Bool) : ∃ H, Good s H := by
  obtain ⟨R,hr,hrc,hrd⟩ := seed s
  have lo := spare_lo s
  have hi := spare_hi s
  have cap := eligible_total s
  obtain ⟨J,hrj,hj,hjc⟩ := exists_subsuperset_card_eq hr
    (show R.card ≤ (raw s).card - (total s + unit s) by omega)
    (show (raw s).card - (total s + unit s) ≤ (eligible s).card by omega)
  have js : J ⊆ raw s := hj.trans (filter_subset _ _)
  refine ⟨raw s \ J,sdiff_subset,?_,?_,?_,?_⟩
  · intro h hh hn
    exact mem_sdiff.mpr ⟨hh,fun h' => hn (mem_filter.mp (hj h')).2⟩
  · rw [card_sdiff_of_subset js,hjc]
    omega
  · intro a ha
    have he := deg_diff js a
    have hu := (deg_mono hj a).trans (eligible_upper s a)
    have hraw := deg_raw s ha
    have hl := (link_range s a).2
    rw [Nat.choose_two_right] at hraw
    unfold floorDeg high at *
    simp only [N_eq] at *
    omega
  · intro a ha
    have he := deg_diff js a
    have hu := (hrd a ha).trans (deg_mono hrj a)
    have hraw := deg_raw s ha
    have hl := rate_le s a
    rw [← hraw]
    omega

end
end ScarLift
