import Mathlib

theorem Conjectures.CenterManuscripts.ComponentClassification : (by
  classical
  exact ∀ (I : Finset ℕ) (Z : ℕ → Set (ℚ × ℚ)) (L : ℕ → Finset (ℚ × ℚ)) (u : ℕ → Bool), (∀ i ∈ I, if u i then (Z i).Infinite else Z i = ↑(L i)) → (if ∃ i ∈ I, u i = true then (⋃ i ∈ I, Z i).Infinite else (⋃ i ∈ I, Z i) = ↑(I.biUnion L))) := by
  intro I Z L u h
  split_ifs with h_ex
  · rcases h_ex with ⟨i, hi, hui⟩
    have hZi : (Z i).Infinite := by
      have hi' := h i hi
      simp only [hui, ↓reduceIte] at hi'
      exact hi'
    exact hZi.mono (Set.subset_biUnion_of_mem (u := Z) hi)
  · have hZ : ∀ i ∈ I, Z i = ↑(L i) := by
      intro i hi
      have hui : u i = false := by
        cases h_ui : u i with
        | false => rfl
        | true => exact False.elim (h_ex ⟨i, hi, h_ui⟩)
      have hi' := h i hi
      simp only [hui, Bool.false_eq_true, ↓reduceIte] at hi'
      exact hi'
    ext x
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      rw [hZ i hi, Finset.mem_coe] at hx
      exact ⟨i, hi, hx⟩
    · rintro ⟨i, hi, hx⟩
      refine ⟨i, hi, ?_⟩
      rw [hZ i hi, Finset.mem_coe]
      exact hx
