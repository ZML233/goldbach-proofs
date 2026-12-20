import Mathlib.Data.Finset.Card

open Finset

set_option maxHeartbeats 650000 in

theorem Conjectures.Goldbach.Hpz37mTwo : (by
  classical
  exact
    ∀ (X Y Z T : Finset ℕ) (a b : ℕ),
      let s := fun A B D : Finset ℕ => (A ∩ D).card + (B \ D).card
      let c := ((X \ Y) ∩ (T \ Z)).card + ((Z \ T) ∩ (Y \ X)).card
      ((∃ D : Finset ℕ, a ≤ s X Y D ∧ b ≤ s Z T D) ↔
        a ≤ (X ∪ Y).card ∧ b ≤ (Z ∪ T).card ∧
        a+b+c ≤ (X ∪ Y).card + (Z ∪ T).card)) := by
  classical
  intro X Y Z T a b
  let s := fun A B D : Finset ℕ => (A ∩ D).card + (B \ D).card
  let L := fun A B D : Finset ℕ => ((A \ B) \ D) ∪ ((B \ A) ∩ D)
  let C := ((X \ Y) ∩ (T \ Z)) ∪ ((Z \ T) ∩ (Y \ X))
  have splitScore (A B D : Finset ℕ) :
      s A B D + (L A B D).card = (A ∪ B).card := by
    have d1 : Disjoint (A ∩ D) (B \ D) := by
      exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
    have d2 : Disjoint (A ∩ D ∪ (B \ D)) (L A B D) := by
      rw [disjoint_left]
      intro x h g
      simp only [L,mem_union,mem_inter,mem_sdiff] at h g
      grind only
    have he : (A ∩ D ∪ (B \ D)) ∪ L A B D = A ∪ B := by
      ext x
      simp only [L,mem_union,mem_inter,mem_sdiff]
      grind only
    dsimp only [s]
    rw [← card_union_of_disjoint d1,← card_union_of_disjoint d2,he]
  have hc : C.card = ((X \ Y) ∩ (T \ Z)).card + ((Z \ T) ∩ (Y \ X)).card := by
    apply card_union_of_disjoint
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_sdiff.mp (mem_inter.mp hy).2).1
  dsimp only
  rw [← hc]
  constructor
  · rintro ⟨D,h1,h2⟩
    have hsub : C ⊆ L X Y D ∪ L Z T D := by
      intro x hx
      simp only [C,L,mem_inter,mem_union,mem_sdiff] at hx ⊢
      grind only
    have hc' := (card_le_card hsub).trans (card_union_le _ _)
    have h3 := splitScore X Y D
    have h4 := splitScore Z T D
    change a ≤ s X Y D at h1
    change b ≤ s Z T D at h2
    omega
  · rintro ⟨ha,hb,hab⟩
    obtain ⟨E,he,hce⟩ := exists_subset_card_eq
      (show a + C.card - (X ∪ Y).card ≤ C.card by omega)
    let D := ((X \ Y) \ ((T \ Z) \ E)) ∪ ((Z \ T) \ ((Y \ X) ∩ E))
    have h1 : L X Y D ⊆ C \ E := by
      intro x hx
      simp only [L,D,C,mem_inter,mem_union,mem_sdiff] at hx ⊢
      grind only
    have h2 : L Z T D ⊆ E := by
      intro x hx
      simp only [L,D,mem_inter,mem_union,mem_sdiff] at hx
      grind only
    have p := card_le_card h1
    have q := card_le_card h2
    have hc' := card_sdiff_add_card_eq_card he
    have h3 := splitScore X Y D
    have h4 := splitScore Z T D
    refine ⟨D,?_⟩
    change a ≤ s X Y D ∧ b ≤ s Z T D
    omega
