import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz54vRealize : (by
  classical
  exact
    ∀ (L R H : Finset ℕ) (m n : ℕ), m ≤ L.card → n ≤ R.card →
      ((∃ A ⊆ L, ∃ B ⊆ R, A.card = m ∧ B.card = n ∧ A ∩ B = H) ↔
        (H ⊆ L ∩ R ∧ H.card ≤ m ∧ H.card ≤ n ∧ m+n ≤ (L ∪ R).card + H.card))) := by
  classical
  intro L R H m n hm hn
  constructor
  · rintro ⟨A,ha,B,hb,rfl,rfl,rfl⟩
    have h := card_le_card (union_subset_union ha hb)
    have := card_union_add_card_inter A B
    exact ⟨inter_subset_inter ha hb, card_le_card inter_subset_left,
      card_le_card inter_subset_right, by omega⟩
  · rintro ⟨hs,h1,h2,ht⟩
    have hl : H ⊆ L := hs.trans inter_subset_left
    have hr : H ⊆ R := hs.trans inter_subset_right
    obtain ⟨X,hx,ex⟩ := exists_subset_card_eq
      (show min (m-H.card) (L \ R).card ≤ (L \ R).card from min_le_right _ _)
    have hd : Disjoint X R := (show Disjoint (L \ R) R from sdiff_disjoint).mono_left hx
    let U := H ∪ X
    have hu : U ⊆ L := union_subset hl (hx.trans sdiff_subset)
    have eu : U.card = H.card + X.card := card_union_of_disjoint (hd.mono_right hr).symm
    have he : m-U.card ≤ (L \ U).card := by
      rw [card_sdiff_of_subset hu]
      omega
    obtain ⟨Y,hy,ey⟩ := exists_subset_card_eq he
    let A := U ∪ Y
    have ha : A ⊆ L := union_subset hu (hy.trans sdiff_subset)
    have ea : A.card = m := by
      unfold A
      rw [card_union_of_disjoint (sdiff_disjoint.mono_left hy).symm]
      omega
    have hx' : X ⊆ A \ R :=
      fun x h => mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ h),disjoint_left.mp hd h⟩
    have he' : n-H.card ≤ (R \ A).card := by
      have hc := card_le_card hx'
      have e1 := card_sdiff_add_card_inter A R
      have e2 := card_sdiff_add_card_inter R A
      rw [inter_comm R A] at e2
      have e3 := card_sdiff_add_card_inter L R
      have e4 := card_union_add_card_inter L R
      omega
    obtain ⟨Z,hz,ez⟩ := exists_subset_card_eq he'
    have hh : H ⊆ A := fun x h => mem_union_left _ (mem_union_left _ h)
    have dz : Disjoint Z A := sdiff_disjoint.mono_left hz
    refine ⟨A,ha,H ∪ Z,union_subset hr (hz.trans sdiff_subset),ea,?_,?_⟩
    · rw [card_union_of_disjoint (dz.mono_right hh).symm]
      omega
    · ext x
      rw [mem_inter]
      exact ⟨fun ⟨h,t⟩ => (mem_union.mp t).resolve_right (fun hx => disjoint_left.mp dz hx h),
        fun h => ⟨hh h,mem_union_left _ h⟩⟩
