import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Patterns

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem powerset5 {V : Type} [DecidableEq V] (a b c d e : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a,b,c,d,e} : Finset V).powersetCard 3 =
      {{a,b,c},{a,b,d},{a,c,d},{b,c,d},{a,b,e},{a,c,e},{b,c,e},{a,d,e},{b,d,e},{c,d,e}} := by
  have hp : ({d,e} : Finset V).powersetCard 2 = {{d,e}} := by
    simpa only [card_pair hde] using powersetCard_self ({d,e} : Finset V)
  rw [powersetCard_succ_insert (show a ∉ ({b,c,d,e} : Finset V) by simp [hab,hac,had,hae]),
    powerset4 b c d e hbc hbd hbe hcd hce hde,
    powersetCard_succ_insert (show b ∉ ({c,d,e} : Finset V) by simp [hbc,hbd,hbe]),
    powersetCard_succ_insert (show c ∉ ({d,e} : Finset V) by simp [hcd,hce]), hp]
  simp [powersetCard_one]
  ext g
  simp [or_comm,or_left_comm]

theorem nine_exclude (a b c d e : Pt) (hx : ({a,b,c} : Bl) ∈ C)
    (hd : d ∉ ({a,b,c} : Bl)) (he : e ∉ ({d,a,b,c} : Bl)) (hn : nineOK a b c d e)
    (g : Bl) (hg : g ∈ C) (hsub : g ⊆ ({e,d,a,b,c} : Bl)) : g = {a,b,c} := by
  obtain ⟨hab,hac,hbc⟩ := triple_ne hx
  simp only [mem_insert,mem_singleton,not_or] at hd he
  obtain ⟨hda,hdb,hdc⟩ := hd
  obtain ⟨hed,hea,heb,hec⟩ := he
  have hs : g ∈ ({a,b,c,d,e} : Bl).powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨hsub.trans ?_,C_card hg⟩
    intro z hz
    simp only [mem_insert,mem_singleton] at hz ⊢
    tauto
  rw [powerset5 a b c d e hab hac (Ne.symm hda) (Ne.symm hea) hbc (Ne.symm hdb) (Ne.symm heb)
    (Ne.symm hdc) (Ne.symm hec) (Ne.symm hed)] at hs
  simp only [mem_insert,mem_singleton] at hs
  obtain ⟨h1,h2⟩ := C_mono hx
  simp only [nineOK,nine,Bool.and_eq_true] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p,q⟩,r⟩,s⟩,t⟩,u⟩,v⟩,w⟩,y⟩ := hn
  rw [h1] at q t
  rw [h1,h2] at r u
  rcases hs with h|h|h|h|h|h|h|h|h|h
  · exact h
  · exact (edge_off p (h ▸ hg)).elim
  · exact (edge_off q (h ▸ hg)).elim
  · exact (edge_off r (h ▸ hg)).elim
  · exact (edge_off s (h ▸ hg)).elim
  · exact (edge_off t (h ▸ hg)).elim
  · exact (edge_off u (h ▸ hg)).elim
  · exact (edge_off v (h ▸ hg)).elim
  · exact (edge_off w (h ▸ hg)).elim
  · exact (edge_off y (h ▸ hg)).elim

theorem extend (s : Bool) {x : Bl} (hx : x ∈ C) (D : Bl)
    (hsub : x ⊆ D) (hD : D.card ≤ 8) :
    ∃ d ∈ side s, ∃ e ∈ side s, d ∉ D ∧ e ∉ insert d D ∧ unmarked d ∧ unmarked e ∧
      ∀ g ∈ C, g ⊆ insert e (insert d x) → g = x := by
  obtain ⟨a,b,c,rfl,hab,hbc⟩ := C_order hx
  have hk := checked (cls a) (cls b) hab (cls c) hbc _ (C_allowed hx hab hbc)
  obtain ⟨d,hd,e,he,hnd,hne,hud,hue,hn⟩ := realize_nine s a b c D hD _ hk
  exact ⟨d,hd,e,he,hnd,hne,hud,hue,nine_exclude _ _ _ _ _ hx
    (fun h => hnd (hsub h)) (fun h => hne (insert_subset_insert d hsub h)) hn⟩

end
end ScarLift
