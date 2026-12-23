import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Tauto

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 7.2c0: any C3,C5-free graph on at most 6 vertices is bipartite.
-/


namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge6Col

variable {D V : Type*}

set_option maxHeartbeats 4000000 in
lemma bipartite_of_C3_C5_free (R : V → V → Prop)
    (hsym : ∀ u v, R u v → R v u) (hirr : ∀ u, ¬ R u u)
    (hno3 : ∀ a b c, R a b → R b c → ¬ R c a)
    (hno5 : ∀ a b c d e, ([a, b, c, d, e] : List V).Nodup →
      R a b → R b c → R c d → R d e → ¬ R e a)
    (S : Finset V) (hcard : S.card ≤ 6) :
    ∃ col : V → Bool, ∀ u ∈ S, ∀ v ∈ S, R u v → col u ≠ col v := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hemp : S = ∅
    · subst hemp; exact ⟨fun _ => false, by simp⟩
    · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let L0 : Finset V := {v0}
      let L1 : Finset V := S.filter (fun x => R v0 x)
      let U1 := L0 ∪ L1
      let L2 : Finset V := (S \ U1).filter (fun x => ∃ a ∈ L1, R a x)
      let U2 := U1 ∪ L2
      let L3 : Finset V := (S \ U2).filter (fun x => ∃ a ∈ L2, R a x)
      let U3 := U2 ∪ L3
      let L4 : Finset V := (S \ U3).filter (fun x => ∃ a ∈ L3, R a x)
      let U4 := U3 ∪ L4
      let L5 : Finset V := (S \ U4).filter (fun x => ∃ a ∈ L4, R a x)
      let C := U4 ∪ L5
      have hd01 : Disjoint L0 L1 := Finset.disjoint_left.mpr fun x h0 h1 =>
        hirr v0 ((Finset.mem_singleton.mp h0) ▸ (Finset.mem_filter.mp h1).2)
      have hU1_sub : U1 ⊆ S := Finset.union_subset (Finset.singleton_subset_iff.mpr hv0) (Finset.filter_subset _ _)
      have hd12 : Disjoint U1 L2 := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1
      have hU2_sub : U2 ⊆ S := Finset.union_subset hU1_sub (Finset.sdiff_subset.trans' (Finset.filter_subset _ _))
      have hd23 : Disjoint U2 L3 := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1
      have hU3_sub : U3 ⊆ S := Finset.union_subset hU2_sub (Finset.sdiff_subset.trans' (Finset.filter_subset _ _))
      have hd34 : Disjoint U3 L4 := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1
      have hU4_sub : U4 ⊆ S := Finset.union_subset hU3_sub (Finset.sdiff_subset.trans' (Finset.filter_subset _ _))
      have hd45 : Disjoint U4 L5 := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 h1
      have hC_sub : C ⊆ S := Finset.union_subset hU4_sub (Finset.sdiff_subset.trans' (Finset.filter_subset _ _))
      have hcard_sum : L0.card + L1.card + L2.card + L3.card + L4.card + L5.card = C.card := by
        show L0.card + L1.card + L2.card + L3.card + L4.card + L5.card = (U4 ∪ L5).card
        rw [Finset.card_union_of_disjoint hd45, Finset.card_union_of_disjoint hd34,
            Finset.card_union_of_disjoint hd23, Finset.card_union_of_disjoint hd12,
            Finset.card_union_of_disjoint hd01]
      have hC_le6 : C.card ≤ 6 := le_trans (Finset.card_le_card hC_sub) hcard
      have hL0_c : L0.card = 1 := Finset.card_singleton v0
      have hind0 : ∀ x ∈ L0, ∀ y ∈ L0, ¬ R x y := fun x hx y hy => by
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact hirr v0
      have hind1 : ∀ x ∈ L1, ∀ y ∈ L1, ¬ R x y := fun x hx y hy hxy =>
        hno3 v0 x y (Finset.mem_filter.mp hx).2 hxy (hsym _ _ (Finset.mem_filter.mp hy).2)
      have hind2 : ∀ x ∈ L2, ∀ y ∈ L2, ¬ R x y := fun x hx y hy hxy => by
        obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨b, hb, hby⟩ := (Finset.mem_filter.mp hy).2
        by_cases hab : a = b
        · subst hab; exact hno3 a x y hax hxy (hsym _ _ hby)
        · have hx_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
          have hy_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
          have hxy_ne : x ≠ y := fun h => by subst h; exact hirr x hxy
          have hnod : ([v0, a, x, y, b] : List V).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
            refine ⟨?_, ?_, ?_, ?_, by simp⟩
            · rintro (rfl | rfl | rfl | rfl)
              · exact hirr v0 (Finset.mem_filter.mp ha).2
              · exact hx_not (Finset.mem_union_left _ (Finset.mem_singleton_self _))
              · exact hy_not (Finset.mem_union_left _ (Finset.mem_singleton_self _))
              · exact hirr v0 (Finset.mem_filter.mp hb).2
            · rintro (rfl | rfl | rfl)
              · exact hx_not (Finset.mem_union_right _ ha)
              · exact hy_not (Finset.mem_union_right _ ha)
              · exact hab rfl
            · rintro (rfl | rfl)
              · exact hxy_ne rfl
              · exact hx_not (Finset.mem_union_right _ hb)
            · rintro rfl; exact hy_not (Finset.mem_union_right _ hb)
          exact hno5 v0 a x y b hnod (Finset.mem_filter.mp ha).2 hax hxy (hsym _ _ hby) (hsym _ _ (Finset.mem_filter.mp hb).2)
      have hind3 : ∀ x ∈ L3, ∀ y ∈ L3, ¬ R x y := fun x hx y hy hxy => by
        obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨b, hb, hby⟩ := (Finset.mem_filter.mp hy).2
        by_cases hab : a = b
        · subst hab; exact hno3 a x y hax hxy (hsym _ _ hby)
        · obtain ⟨l1, hl1, hl1a⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨l1', hl1', hl1'b⟩ := (Finset.mem_filter.mp hb).2
          have hL2_ge2 : 2 ≤ L2.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
          have hL3_ge2 : 2 ≤ L3.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, fun h => hirr x (h ▸ hxy)⟩
          have hL1_ge1 : 1 ≤ L1.card := Finset.one_le_card.mpr ⟨l1, hl1⟩
          have hL1_c1 : L1.card = 1 := by omega
          have hl1_eq : l1' = l1 := Finset.card_le_one.mp (le_of_eq hL1_c1) l1' hl1' l1 hl1
          rw [hl1_eq] at hl1'b
          have hxy_ne : x ≠ y := fun h => hirr x (h ▸ hxy)
          have hx_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
          have hy_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
          have ha_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2
          have hb_not := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2
          have hnod : ([l1, a, x, y, b] : List V).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
            refine ⟨?_, ?_, ?_, ?_, by simp⟩
            · rintro (rfl | rfl | rfl | rfl)
              · exact ha_not (Finset.mem_union_right _ hl1)
              · exact hx_not (Finset.mem_union_left _ (Finset.mem_union_right _ hl1))
              · exact hy_not (Finset.mem_union_left _ (Finset.mem_union_right _ hl1))
              · exact hb_not (Finset.mem_union_right _ hl1)
            · rintro (rfl | rfl | rfl)
              · exact hx_not (Finset.mem_union_right _ ha)
              · exact hy_not (Finset.mem_union_right _ ha)
              · exact hab rfl
            · rintro (rfl | rfl)
              · exact hxy_ne rfl
              · exact hx_not (Finset.mem_union_right _ hb)
            · rintro rfl; exact hy_not (Finset.mem_union_right _ hb)
          exact hno5 l1 a x y b hnod hl1a hax hxy (hsym _ _ hby) (hsym _ _ hl1'b)
      have hind4 : ∀ x ∈ L4, ∀ y ∈ L4, ¬ R x y := fun x hx y hy hxy => by
        obtain ⟨a, ha, hax⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨b, hb, hby⟩ := (Finset.mem_filter.mp hy).2
        by_cases hab : a = b
        · subst hab; exact hno3 a x y hax hxy (hsym _ _ hby)
        · obtain ⟨l2, hl2, _⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨l1, hl1, _⟩ := (Finset.mem_filter.mp hl2).2
          have hL1_ge1 : 1 ≤ L1.card := Finset.one_le_card.mpr ⟨l1, hl1⟩
          have hL2_ge1 : 1 ≤ L2.card := Finset.one_le_card.mpr ⟨l2, hl2⟩
          have hL3_ge2 : 2 ≤ L3.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
          have hL4_ge2 : 2 ≤ L4.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, fun h => hirr x (h ▸ hxy)⟩
          omega
      have hind5 : ∀ x ∈ L5, ∀ y ∈ L5, ¬ R x y := fun x hx y hy hxy => by
        obtain ⟨l4, hl4, _⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨l3, hl3, _⟩ := (Finset.mem_filter.mp hl4).2
        obtain ⟨l2, hl2, _⟩ := (Finset.mem_filter.mp hl3).2
        obtain ⟨l1, hl1, _⟩ := (Finset.mem_filter.mp hl2).2
        have h1 : 1 ≤ L1.card := Finset.one_le_card.mpr ⟨l1, hl1⟩
        have h2 : 1 ≤ L2.card := Finset.one_le_card.mpr ⟨l2, hl2⟩
        have h3 : 1 ≤ L3.card := Finset.one_le_card.mpr ⟨l3, hl3⟩
        have h4 : 1 ≤ L4.card := Finset.one_le_card.mpr ⟨l4, hl4⟩
        have h5 : 2 ≤ L5.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, fun h => hirr x (h ▸ hxy)⟩
        omega
      have hno_cross : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ R x y := fun x hx y hy hxy => by
        have hyS := (Finset.mem_sdiff.mp hy).1
        have hyN := (Finset.mem_sdiff.mp hy).2
        have hU1C : ∀ z, z ∈ U1 → z ∈ C := fun z h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have hU2C : ∀ z, z ∈ U2 → z ∈ C := fun z h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hU3C : ∀ z, z ∈ U3 → z ∈ C := fun z h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
        have hU4C : ∀ z, z ∈ U4 → z ∈ C := fun z h => Finset.mem_union_left _ h
        have hx' : x ∈ L0 ∨ x ∈ L1 ∨ x ∈ L2 ∨ x ∈ L3 ∨ x ∈ L4 ∨ x ∈ L5 := by
          have h := hx
          simp only [C, U4, U3, U2, U1, Finset.mem_union] at h
          tauto
        rcases hx' with hx0 | hx1 | hx2 | hx3 | hx4 | hx5
        · rw [Finset.mem_singleton.mp hx0] at hxy
          exact hyN (hU1C y (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyS, hxy⟩)))
        · by_cases hy1 : y ∈ U1
          · exact hyN (hU1C y hy1)
          · have hyL2 : y ∈ L2 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hy1⟩, x, hx1, hxy⟩
            exact hyN (hU2C y (Finset.mem_union_right _ hyL2))
        · by_cases hy2 : y ∈ U2
          · exact hyN (hU2C y hy2)
          · have hyL3 : y ∈ L3 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hy2⟩, x, hx2, hxy⟩
            exact hyN (hU3C y (Finset.mem_union_right _ hyL3))
        · by_cases hy3 : y ∈ U3
          · exact hyN (hU3C y hy3)
          · have hyL4 : y ∈ L4 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hy3⟩, x, hx3, hxy⟩
            exact hyN (hU4C y (Finset.mem_union_right _ hyL4))
        · by_cases hy4 : y ∈ U4
          · exact hyN (hU4C y hy4)
          · have hyL5 : y ∈ L5 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hy4⟩, x, hx4, hxy⟩
            exact hyN (Finset.mem_union_right _ hyL5)
        · obtain ⟨l4, hl4, _⟩ := (Finset.mem_filter.mp hx5).2
          obtain ⟨l3, hl3, _⟩ := (Finset.mem_filter.mp hl4).2
          obtain ⟨l2, hl2, _⟩ := (Finset.mem_filter.mp hl3).2
          obtain ⟨l1, hl1, _⟩ := (Finset.mem_filter.mp hl2).2
          have h1 : 1 ≤ L1.card := Finset.one_le_card.mpr ⟨l1, hl1⟩
          have h2 : 1 ≤ L2.card := Finset.one_le_card.mpr ⟨l2, hl2⟩
          have h3 : 1 ≤ L3.card := Finset.one_le_card.mpr ⟨l3, hl3⟩
          have h4 : 1 ≤ L4.card := Finset.one_le_card.mpr ⟨l4, hl4⟩
          have h5 : 1 ≤ L5.card := Finset.one_le_card.mpr ⟨x, hx5⟩
          have hSC : C = S := Finset.eq_of_subset_of_card_le hC_sub (by omega)
          exact hyN (hSC ▸ hyS)
      have hno_skip0 : ∀ y, y ∈ L2 ∨ y ∈ L3 ∨ y ∈ L4 ∨ y ∈ L5 → ¬ R v0 y := fun y hy h => by
        have hyS : y ∈ S := by rcases hy with hy | hy | hy | hy <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
        have hy1 : y ∈ L1 := Finset.mem_filter.mpr ⟨hyS, h⟩
        rcases hy with hy | hy | hy | hy
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_right _ hy1)
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hy1))
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hy1)))
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hy1))))
      have hno_skip1 : ∀ x ∈ L1, ∀ y, y ∈ L3 ∨ y ∈ L4 ∨ y ∈ L5 → ¬ R x y := fun x hx y hy h => by
        have hnotU1 : y ∉ U1 := by
          rcases hy with hy | hy | hy
          · exact fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ h1)
          · exact fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
          · exact fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h1)))
        have hyS : y ∈ S := by rcases hy with hy | hy | hy <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
        have hy2 : y ∈ L2 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hnotU1⟩, ⟨x, hx, h⟩⟩
        rcases hy with hy | hy | hy
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_right _ hy2)
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hy2))
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hy2)))
      have hno_skip2 : ∀ x ∈ L2, ∀ y, y ∈ L4 ∨ y ∈ L5 → ¬ R x y := fun x hx y hy h => by
        have hnotU2 : y ∉ U2 := by
          rcases hy with hy | hy
          · exact fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ h1)
          · exact fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        have hyS : y ∈ S := by rcases hy with hy | hy <;> exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
        have hy3 : y ∈ L3 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hnotU2⟩, ⟨x, hx, h⟩⟩
        rcases hy with hy | hy
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_right _ hy3)
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hy3))
      have hno_skip3 : ∀ x ∈ L3, ∀ y ∈ L5, ¬ R x y := fun x hx y hy h => by
        have hnotU3 : y ∉ U3 := fun h1 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_left _ h1)
        have hyS : y ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
        have hy4 : y ∈ L4 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hnotU3⟩, ⟨x, hx, h⟩⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_union_right _ hy4)
      have hsdiff_c := Finset.card_sdiff_add_card_eq_card hC_sub
      have hlt : (S \ C).card < n := by omega
      obtain ⟨colR, hcolR⟩ := ih (S \ C).card hlt (S \ C) (le_trans (Finset.card_le_card Finset.sdiff_subset) hcard) rfl
      have hC_l : ∀ z, z ∈ C → z ∈ L0 ∨ z ∈ L1 ∨ z ∈ L2 ∨ z ∈ L3 ∨ z ∈ L4 ∨ z ∈ L5 := fun z hz => by
        simp only [C, U4, U3, U2, U1, Finset.mem_union] at hz; tauto
      have hdisj_eo : ∀ x, (x ∈ L0 ∨ x ∈ L2 ∨ x ∈ L4) → ¬ (x ∈ L1 ∨ x ∈ L3 ∨ x ∈ L5) := by
        intro x he ho
        rcases he with h | h | h <;> rcases ho with h' | h' | h'
        · exact Finset.disjoint_left.mp hd01 h h'
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_union_right _ h')
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').1).2 (Finset.mem_union_right _ h)
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_union_right _ h')
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').1).2 (Finset.mem_union_right _ h)
      have hEv : ∀ x, (x ∈ L0 ∨ x ∈ L2 ∨ x ∈ L4) → decide (x ∈ L0 ∨ x ∈ L2 ∨ x ∈ L4) = true := fun x h => decide_eq_true h
      have hOd : ∀ x, (x ∈ L1 ∨ x ∈ L3 ∨ x ∈ L5) → decide (x ∈ L0 ∨ x ∈ L2 ∨ x ∈ L4) = false := fun x h => decide_eq_false (fun h0 => hdisj_eo x h0 h)
      have hL0 : ∀ x, x ∈ L0 → x = v0 := fun x hx => Finset.mem_singleton.mp hx
      clear_value C U4 U3 U2 U1 L5 L4 L3 L2 L1 L0
      refine ⟨fun x => if x ∈ C then decide (x ∈ L0 ∨ x ∈ L2 ∨ x ∈ L4) else colR x, fun u hu v hv huv => ?_⟩
      by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
      · simp only [huC, hvC, ↓reduceIte]
        have hu_l := hC_l u huC
        have hv_l := hC_l v hvC
        rcases hu_l with h | h | h | h | h | h <;> rcases hv_l with h' | h' | h' | h' | h' | h'
        all_goals first
          | exact absurd huv (hind0 u h v h')
          | exact absurd huv (hind1 u h v h')
          | exact absurd huv (hind2 u h v h')
          | exact absurd huv (hind3 u h v h')
          | exact absurd huv (hind4 u h v h')
          | exact absurd huv (hind5 u h v h')
          | (rw [hL0 u h] at huv; exact absurd huv (hno_skip0 v (by first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr h')) | exact Or.inr h' | exact Or.inr (Or.inr h'))))
          | (rw [hL0 v h'] at huv; exact absurd (hsym _ _ huv) (hno_skip0 u (by first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h)) | exact Or.inr h | exact Or.inr (Or.inr h))))
          | exact absurd huv (hno_skip1 u h v (by first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr h')) | exact Or.inr h' | exact Or.inr (Or.inr h')))
          | exact absurd (hsym _ _ huv) (hno_skip1 v h' u (by first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h)) | exact Or.inr h | exact Or.inr (Or.inr h)))
          | exact absurd huv (hno_skip2 u h v (by first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr h')) | exact Or.inr h' | exact Or.inr (Or.inr h')))
          | exact absurd (hsym _ _ huv) (hno_skip2 v h' u (by first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h)) | exact Or.inr h | exact Or.inr (Or.inr h)))
          | exact absurd huv (hno_skip3 u h v h')
          | exact absurd (hsym _ _ huv) (hno_skip3 v h' u h)
          | (rw [hEv u (by first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h)) | exact Or.inr h | exact Or.inr (Or.inr h)), hOd v (by first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr h')) | exact Or.inr h' | exact Or.inr (Or.inr h'))]; simp)
          | (rw [hOd u (by first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h)) | exact Or.inr h | exact Or.inr (Or.inr h)), hEv v (by first | exact Or.inl h' | exact Or.inr (Or.inl h') | exact Or.inr (Or.inr (Or.inl h')) | exact Or.inr (Or.inr (Or.inr h')) | exact Or.inr h' | exact Or.inr (Or.inr h'))]; simp)
      · exact absurd huv (hno_cross u huC v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩))
      · exact absurd (hsym _ _ huv) (hno_cross v hvC u (Finset.mem_sdiff.mpr ⟨hu, huC⟩))
      · simp only [huC, hvC, ↓reduceIte]
        exact hcolR u (Finset.mem_sdiff.mpr ⟨hu, huC⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩) huv

end ExcessLarge6Col

end Conjectures.ArxivProblems.TriangularMinusOneAux
