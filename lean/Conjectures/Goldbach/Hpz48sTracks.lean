import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz48sTracks : (by
  classical
  exact
    ∀ (r : ℕ) (p : ℕ → Fin r → ℕ),
      (∀ i, StrictMono (p i)) →
      ∃ q : ℕ → Fin r → ℕ, (∀ i, StrictMono (q i)) ∧
        (∀ j, Monotone (fun i => q i j)) ∧
        ∀ i j, (∀ h ≤ i, p h j ≤ q i j) ∧
          ∃ h ≤ i, p h j = q i j ∧
            (q i j ∉ Set.range (p i) →
              (Finset.univ.filter (fun k => p h k < q i j)).card <
              (Finset.univ.filter (fun k => p i k < q i j)).card)) := by
  classical
  intro r p hp
  have mx (i : ℕ) (j : Fin r) : ∃ h, h ≤ i ∧ ∀ k ≤ i, p k j ≤ p h j := by
    obtain ⟨h,hm,hh⟩ := exists_max_image (range (i+1)) (fun k => p k j)
      ⟨i,mem_range.mpr (by omega)⟩
    exact ⟨h,Nat.le_of_lt_succ (mem_range.mp hm),fun k hk => hh k (mem_range.mpr (by omega))⟩
  choose a ha hm using mx
  let q := fun i j => p (a i j) j
  refine ⟨q,?_,?_,?_⟩
  · intro i j k hjk
    exact ((hp (a i j)) hjk).trans_le (hm i k (a i j) (ha i j))
  · intro j i k hik
    exact hm k j (a i j) ((ha i j).trans hik)
  · intro i j
    refine ⟨hm i j,a i j,ha i j,rfl,?_⟩
    intro hn
    have hj : p i j < q i j := lt_of_le_of_ne (hm i j i le_rfl)
      (fun he => hn ⟨j,he⟩)
    apply card_lt_card
    constructor
    · intro k hk
      have hkj : k < j := (hp (a i j)).lt_iff_lt.mp (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_univ _,((hp i) hkj).trans hj⟩
    · intro h
      have he := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hj⟩))).2
      exact (lt_irrefl (q i j)) he
