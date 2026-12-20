import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz59aExchange : (by
  classical
  exact
    ∀ (P T D : Finset ℕ),
      let ok := fun S : Finset ℕ => S ⊆ P ∧ ∀ x ∈ P, ∀ y ∈ P, x+y ∈ T → (x ∈ S ∨ y ∈ S)
      let safe := fun A : Finset ℕ => ∀ x ∈ A, ∀ y ∈ A, x+y ∉ T
      let N := fun A : Finset ℕ => (P \ D).filter (fun y => ∃ x ∈ A, x+y ∈ T)
      ok D →
      ((∀ S : Finset ℕ, ok S → D.card ≤ S.card) ↔
        (∀ A : Finset ℕ, A ⊆ D → safe A → A.card ≤ (N A).card))) := by
  classical
  intro P T D ok safe N hD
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
  have outside (S : Finset ℕ) (ho : ok S) : N (D \ S) ⊆ S \ D := by
    intro y hy
    obtain ⟨hp,x,hx,hxy⟩ := mem_filter.mp hy
    obtain ⟨xd,xs⟩ := mem_sdiff.mp hx
    obtain ⟨yp,yd⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(ho.2 x (hD.1 xd) y yp hxy).resolve_left xs,yd⟩
  constructor
  · intro hmin A ha hs
    have h₁ := (hmin _ (swap A hs)).trans (card_union_le _ _)
    have h₂ := card_sdiff_add_card_eq_card ha
    omega
  · intro hall S ho
    have safeDS : safe (D \ S) := by
      intro x hx y hy hxy
      obtain ⟨xd,xs⟩ := mem_sdiff.mp hx
      obtain ⟨yd,ys⟩ := mem_sdiff.mp hy
      exact ys ((ho.2 x (hD.1 xd) y (hD.1 yd) hxy).resolve_left xs)
    exact card_sdiff_le_card_sdiff_iff.mp
      ((hall _ sdiff_subset safeDS).trans (card_le_card (outside _ ho)))
