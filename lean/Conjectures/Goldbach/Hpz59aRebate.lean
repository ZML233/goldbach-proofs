import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz59aRebate : (by
  classical
  exact
    ∀ (P T D : Finset ℕ),
      let ok := fun S : Finset ℕ => S ⊆ P ∧ ∀ x ∈ P, ∀ y ∈ P, x+y ∈ T → (x ∈ S ∨ y ∈ S)
      let safe := fun A : Finset ℕ => ∀ x ∈ A, ∀ y ∈ A, x+y ∉ T
      let N := fun A : Finset ℕ => (P \ D).filter (fun y => ∃ x ∈ A, x+y ∈ T)
      ok D →
      (∀ S : Finset ℕ, ok S → D.card ≤ S.card) →
      let E := fun A : Finset ℕ => (N A).card - A.card
      ∀ A B : Finset ℕ, A ⊆ D → B ⊆ D → safe (A ∪ B) →
        E A + E B = E (A ∪ B) + E (A ∩ B) + ((N A ∩ N B) \ N (A ∩ B)).card) := by
  classical
  intro P T D ok safe N hD hmin E A B ha hb hs
  have swap (A : Finset ℕ) (hs : safe A) : ok ((D \ A) ∪ N A) := by
    constructor
    · intro x hx
      rcases mem_union.mp hx with h | h
      · exact hD.1 (mem_sdiff.mp h).1
      · exact (mem_sdiff.mp (mem_filter.mp h).1).1
    · intro x hx y hy hxy
      by_cases lx : x ∈ D \ A
      · exact Or.inl (mem_union_left _ lx)
      by_cases ly : y ∈ D \ A
      · exact Or.inr (mem_union_left _ ly)
      have xa (xd : x ∈ D) : x ∈ A := by
        by_contra h
        exact lx (mem_sdiff.mpr ⟨xd,h⟩)
      have ya (yd : y ∈ D) : y ∈ A := by
        by_contra h
        exact ly (mem_sdiff.mpr ⟨yd,h⟩)
      rcases hD.2 x hx y hy hxy with xd | yd
      · have yn : y ∉ D := fun yd => hs x (xa xd) y (ya yd) hxy
        exact Or.inr (mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hy,yn⟩, x, xa xd, hxy⟩))
      · have xn : x ∉ D := fun xd => hs x (xa xd) y (ya yd) hxy
        exact Or.inl (mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hx,xn⟩, y, ya yd, by rwa [add_comm]⟩))
  have lower (A : Finset ℕ) (ha : A ⊆ D) (hs : safe A) : A.card ≤ (N A).card := by
    have h₁ := (hmin _ (swap A hs)).trans (card_union_le _ _)
    have h₂ := card_sdiff_add_card_eq_card ha
    omega
  have mono {A B : Finset ℕ} (hs : A ⊆ B) : N A ⊆ N B := by
    intro y hy
    obtain ⟨hp,x,hx,hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hp,x,hs hx,hxy⟩
  have meet (A B : Finset ℕ) : N (A ∩ B) ⊆ N A ∩ N B :=
    subset_inter (mono inter_subset_left) (mono inter_subset_right)
  have join (A B : Finset ℕ) : N (A ∪ B) = N A ∪ N B := by
    apply Subset.antisymm _ (union_subset (mono subset_union_left) (mono subset_union_right))
    intro y hy
    obtain ⟨hp,x,hx,hxy⟩ := mem_filter.mp hy
    rcases mem_union.mp hx with ha | hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,x,ha,hxy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,x,hb,hxy⟩)
  have small {A B : Finset ℕ} (hs : safe B) (sub : A ⊆ B) : safe A :=
    fun x hx y hy => hs x (sub hx) y (sub hy)
  have h₁ := lower A ha (small hs subset_union_left)
  have h₂ := lower B hb (small hs subset_union_right)
  have h₃ := lower (A ∪ B) (union_subset ha hb) hs
  have h₄ := lower (A ∩ B) (Subset.trans inter_subset_left ha)
    (small hs (Subset.trans inter_subset_left subset_union_left))
  have h₅ := card_sdiff_add_card_eq_card (meet A B)
  have h₆ := card_union_add_card_inter A B
  have h₇ := card_union_add_card_inter (N A) (N B)
  rw [← join A B] at h₇
  unfold E
  omega
