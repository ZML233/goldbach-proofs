import Mathlib

theorem Conjectures.CenterManuscripts.DeletedFibresFinite : (by
  classical
  exact ∀ (S : Finset ℚ) (Z : Set (ℚ × ℚ)), (∀ s ∈ S, {y : ℚ | (s,y) ∈ Z}.Finite) → {p ∈ Z | p.1 ∈ S}.Finite) := by
  classical
  intro S Z hfin
  have heq : {p ∈ Z | p.1 ∈ S} ⊆ ⋃ s ∈ S, (Prod.mk (s : ℚ)) '' {y : ℚ | (s, y) ∈ Z} := by
    rintro ⟨x, y⟩ ⟨hp, hxS⟩
    simp only [Set.mem_iUnion]
    exact ⟨(x : ℚ), ⟨hxS, y, hp, rfl⟩⟩
  refine Set.Finite.subset (Set.Finite.biUnion S.finite_toSet (fun s hs => (hfin s hs).image (Prod.mk s))) ?_
  exact heq
