import Mathlib

theorem Conjectures.CenterManuscripts.ReverseQuerySet : (by
  classical
  exact ∀ (Z A : Set (ℚ × ℚ)), A ⊆ Z → (Z.Finite → Z ⊆ A) → ((if A.Nonempty then {p : ℚ × ℚ | p.1 = 0} else Z).Infinite ↔ Z.Nonempty)) := by
  intro Z A hAZ hfin
  by_cases hA : A.Nonempty
  · rw [if_pos hA]
    constructor
    · intro _
      rcases hA with ⟨p, hp⟩
      exact ⟨p, hAZ hp⟩
    · intro _
      have hinj : Function.Injective (fun n : ℕ => ((0 : ℚ), (n : ℚ))) := by
        intro a b h
        exact Nat.cast_injective (Prod.mk.inj h).2
      have hsub : Set.range (fun n : ℕ => ((0 : ℚ), (n : ℚ))) ⊆ {p : ℚ × ℚ | p.1 = 0} := by
        rintro _ ⟨n, rfl⟩
        rfl
      exact (Set.infinite_range_of_injective hinj).mono hsub
  · rw [if_neg hA]
    constructor
    · intro hZinf
      exact hZinf.nonempty
    · intro hZne hZfin
      rcases hZne with ⟨p, hp⟩
      exact hA ⟨p, hfin hZfin hp⟩
