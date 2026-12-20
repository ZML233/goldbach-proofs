import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Table
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Neighbors
import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Correction

-- SPDX-License-Identifier: Apache-2.0
namespace ScarLift
open Finset
open scoped Classical
noncomputable section

theorem pick3_map {α β : Type} (f : α → β) (i : ℕ) (a b c : α) :
    f (pick3 i a b c) = pick3 i (f a) (f b) (f c) := by
  unfold pick3
  split_ifs <;> rfl

theorem pick4_map {α β : Type} (f : α → β) (i : ℕ) (a b c d : α) :
    f (pick4 i a b c d) = pick4 i (f a) (f b) (f c) (f d) := by
  unfold pick4
  split_ifs
  · rfl
  · exact pick3_map _ _ _ _ _

theorem C_order {x : Bl} (hx : x ∈ C) :
    ∃ a b c : Pt, x = {a,b,c} ∧ cls a ≤ cls b ∧ cls b ≤ cls c := by
  obtain ⟨L,hL,len,_,hsort⟩ := sorted_representative cls x
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,L⟩⟩⟩⟩ <;>
    simp only [C_card hx,List.length_nil,List.length_cons] at len <;> try omega
  simp at hsort
  exact ⟨a,b,c,by simpa using hL.symm,by tauto,by tauto⟩

theorem C_mono {a b c : Pt} (h : ({a,b,c} : Bl) ∈ C) :
    color a b = color a c ∧ color a c = color b c := by
  obtain ⟨hab,hac,hbc⟩ := triple_ne h
  have hn : ¬mixed color {a,b,c} := fun hh => ((C_mem _).mp h).2 (.inl hh)
  rw [mixed3 color color_sym a b c hab hac hbc] at hn
  simpa using hn

theorem edge_off {a b c : Pt} (h : off (cls a) (cls b) (cls c)
    (color a b) (color a c) (color b c) = true) : ({a,b,c} : Bl) ∉ C := by
  intro hc
  obtain ⟨h1,h2⟩ := C_mono hc
  have hn : ¬special cls {a,b,c} := fun hh => ((C_mem _).mp hc).2 (.inr hh)
  rw [corr_special] at hn
  simp [off,h1,h2,hn] at h

theorem C_allowed {a b c : Pt} (h : ({a,b,c} : Bl) ∈ C)
    (hab : cls a ≤ cls b) (hbc : cls b ≤ cls c) :
    allows (cls a) (cls b) (cls c) (color a b) = true := by
  obtain ⟨h1,h2⟩ := C_mono h
  have hn : ¬special cls {a,b,c} := fun hh => ((C_mem _).mp h).2 (.inr hh)
  rw [special3 cls a b c hab hbc] at hn
  simp only [allows,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true']
  exact ⟨⟨⟨color_valid a b,by rw [h1]; exact color_valid a c⟩,
    by rw [h1,h2]; exact color_valid b c⟩,Bool.eq_false_iff.mpr hn⟩

def nineOK (a b c d e : Pt) : Prop :=
  nine (cls a) (cls b) (cls c) (cls d) (cls e) (color a b)
    (color a d) (color b d) (color c d) (color a e) (color b e) (color c e) (color d e) = true

set_option maxHeartbeats 1200000 in
theorem realize_nine (s : Bool) (a b c : Pt) (D : Bl) (hD : D.card ≤ 8)
    (k : ℕ) (hk : succeeds (cls a) (cls b) (cls c) (color a b) k = true) :
    ∃ d ∈ side s, ∃ e ∈ side s, d ∉ D ∧ e ∉ insert d D ∧ unmarked d ∧ unmarked e ∧
      nineOK a b c d e := by
  simp only [succeeds, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hk
  obtain ⟨⟨hd,he⟩,h⟩ := hk
  rw [← pick3_map cls] at hd
  obtain ⟨d,hdS,hcd,hpd,hud,hnd⟩ :=
    fresh_color s _ _ _ hd D (by omega)
  rw [← hcd,← pick4_map cls] at he
  obtain ⟨e,heS,hce,hpe,hue,hne⟩ :=
    fresh_color s _ _ _ he (insert d D) (by rw [card_insert_of_notMem hnd]; omega)
  refine ⟨d,hdS,e,heS,hnd,hne,hud,hue,?_⟩
  rw [← hcd,← hce] at h
  specialize h (color a d) (color_valid a d) (color b d) (color_valid b d)
    (color c d) (color_valid c d) (color a e) (color_valid a e)
    (color b e) (color_valid b e) (color c e) (color_valid c e)
    (color d e) (color_valid d e)
  have eqd := (pick3_map (fun x => color x d) (ix k) a b c).symm.trans hpd
  have eqe := (pick4_map (fun x => color x e) (iy k) a b c d).symm.trans hpe
  simpa only [nineOK,eqd,eqe,beq_self_eq_true,Bool.not_true,Bool.false_or] using h

end
end ScarLift
