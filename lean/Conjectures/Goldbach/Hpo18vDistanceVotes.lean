import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpo18vDistanceVotes : (by
  classical
  exact
    ∀ (W k e : ℕ) (M : Finset ℕ), 2 ≤ W → (∀ m ∈ M, 0 < m) →
    let hit := fun (S : Finset ℕ) (x m : ℕ) => ∃ y ∈ S, y % m = x % m
    ((∀ S ⊆ Finset.range W, S.card ≤ k → ∀ x < W, ∀ r : ℕ → Prop,
      (M.filter (fun m => ¬ (r m ↔ hit S x m))).card ≤ e →
      (x ∈ S ↔ (M.filter (fun m => ¬ r m)).card ≤ e)) ↔
     (∀ D ⊆ Finset.Ico 1 W, D.card ≤ k →
      2*e < (M.filter (fun m => ∀ d ∈ D, ¬ m ∣ d)).card))) := by

  classical
  intro W k e M hW _ hit
  constructor
  · intro dec D hD hcard
    let A := M.filter (fun m => ∀ d ∈ D, ¬ m ∣ d)
    have no (m : ℕ) : (∀ d ∈ D, ¬ m ∣ d) ↔ ¬ hit D 0 m := by
      simp [hit, Nat.dvd_iff_mod_eq_zero]
    change 2*e < A.card
    by_contra! small
    obtain ⟨B,sub,sz⟩ := exists_subset_card_eq (min_le_right e A.card)
    let r := fun m => m ∉ B
    have err : M.filter (fun m => ¬ (r m ↔ hit D 0 m)) ⊆ A \ B := by
      intro m hm
      obtain ⟨hm,he⟩ := mem_filter.mp hm
      have out : m ∉ B := by
        intro hb
        have hn := (no m).mp (mem_filter.mp (sub hb)).2
        exact he ⟨fun h => False.elim (h hb), fun h => False.elim (hn h)⟩
      have nh : ¬ hit D 0 m := fun h => he ⟨fun _ => h, fun _ => out⟩
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hm,(no m).mpr nh⟩,out⟩
    have miss : M.filter (fun m => ¬ r m) ⊆ B := by
      intro m hm
      exact not_not.mp (mem_filter.mp hm).2
    have few := card_le_card err
    rw [card_sdiff_of_subset sub] at few
    have rangeD : D ⊆ range W := fun d hd => mem_range.mpr (mem_Ico.mp (hD hd)).2
    have z : 0 ∈ D := by
      apply (dec D rangeD hcard 0 (by omega) r ?_).mpr
      · apply le_trans _ (show B.card ≤ e by omega)
        apply card_le_card
        intro m h
        simp only [Finset.mem_filter] at h
        exact not_not.mp h.2
      · apply le_trans _ (show A.card - B.card ≤ e by omega)
        apply le_trans _ few
        apply card_le_card
        intro m h
        simpa only [Finset.mem_filter] using h
    have := (mem_Ico.mp (hD z)).1
    omega
  · intro sep S hs hcard x hx r he
    constructor
    · intro hxS
      apply le_trans _ he
      apply card_le_card
      intro m hm
      obtain ⟨hm,hr⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hm,fun h => hr (h.mpr ⟨x,hxS,rfl⟩)⟩
    · intro hr
      by_contra hxS
      let D := S.image (Nat.dist x)
      have ds : D ⊆ Ico 1 W := by
        intro u hu
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
        have hy' := mem_range.mp (hs hy)
        have ne : x ≠ y := fun h => hxS (h.symm ▸ hy)
        rw [mem_Ico]
        unfold Nat.dist
        omega
      have cv : M.filter (fun m => ∀ d ∈ D, ¬ m ∣ d) ⊆
          M.filter (fun m => ¬ r m) ∪ M.filter (fun m => ¬ (r m ↔ hit S x m)) := by
        intro m hm
        obtain ⟨hm,hd⟩ := mem_filter.mp hm
        by_cases h : r m
        · apply mem_union_right
          refine mem_filter.mpr ⟨hm,fun eq => ?_⟩
          obtain ⟨y,hy,hyx⟩ := eq.mp h
          apply hd _ (mem_image_of_mem (Nat.dist x) hy)
          rcases le_total y x with hle|hle
          · rw [Nat.dist_eq_sub_of_le_right hle]
            exact (Nat.modEq_iff_dvd' hle).mp hyx
          · rw [Nat.dist_eq_sub_of_le hle]
            exact (Nat.modEq_iff_dvd' hle).mp hyx.symm
        · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
      have lower := sep D ds (card_image_le.trans hcard)
      have upper := (card_le_card cv).trans ((card_union_le _ _).trans (Nat.add_le_add hr he))
      omega
