import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.BlockIntersection : (∀ blocks : Finset (Finset (Fin 21)),
    (∀ B ∈ blocks, B.card = 5) →
    (∀ T : Finset (Fin 21), T.card = 4 → ∃! B : Finset (Fin 21), B ∈ blocks ∧ T ⊆ B) →
    ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → (A ∩ B).card ≤ 3) := by
  intro blocks _ huniq A hA B hB hAB
  by_contra hcon
  have h4 : 4 ≤ (A ∩ B).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4
  obtain ⟨C, _, hCuniq⟩ := huniq T hTcard
  have hTA : T ⊆ A := hTsub.trans Finset.inter_subset_left
  have hTB : T ⊆ B := hTsub.trans Finset.inter_subset_right
  have h1 : A = C := hCuniq A ⟨hA, hTA⟩
  have h2 : B = C := hCuniq B ⟨hB, hTB⟩
  exact hAB (h1.trans h2.symm)
