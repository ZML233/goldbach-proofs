import Mathlib

theorem Conjectures.CenterManuscripts.ProductQueryAssembly : (by
  classical
  exact ∀ (I : Finset ℕ) (Z : ℕ → Set (ℚ × ℚ)) (B : Set (ℚ × ℚ)) (g : ℕ → ℚ → ℚ → ℚ), B.Finite → (∀ i ∈ I, (∃ x y, g i x y = 0) ↔ (Z i).Infinite) → ((∃ x y, (∏ i ∈ I, g i x y) = 0) ↔ (B ∪ ⋃ i ∈ I, Z i).Infinite)) := by
  classical
  intro I Z B g hb hg
  constructor
  · rintro ⟨x, y, h⟩ hf
    obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.mp h
    apply (hg i hi).mp ⟨x, y, hz⟩
    exact hf.subset fun _ hp => Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩)
  · intro hinf
    by_contra h
    apply hinf
    refine hb.union (I.finite_toSet.biUnion ?_)
    intro i hi
    by_contra hn
    obtain ⟨x, y, he⟩ := (hg i hi).mpr hn
    exact h ⟨x, y, Finset.prod_eq_zero hi he⟩
