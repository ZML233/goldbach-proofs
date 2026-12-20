import Mathlib

theorem Conjectures.Goldbach.Hpz36mOffset : (by
  classical
  exact
    ∀ (G C : Finset (Finset ℕ)) (X : Finset ℕ) (h : G.Nonempty),
      let p := fun D : Finset ℕ => G.inf' h (fun Y => (D ∪ Y).card)
      let v := C.sup (fun D => p D - (D \ X).card)
      v ≤ p X ∧ (X ∈ C → v = p X)) := by
  classical
  intro G C X h p v
  have hv_le : v ≤ p X := by
    refine Finset.sup_le fun D _ => ?_
    refine Finset.le_inf' h _ fun Y hY => ?_
    have h1 : p D ≤ (D ∪ Y).card := Finset.inf'_le (fun Z => (D ∪ Z).card) hY
    have hsub : D ∪ Y ⊆ (X ∪ Y) ∪ (D \ X) := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hxD | hxY
      · by_cases hxX : x ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxX)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxD, hxX⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxY)
    have h2 : (D ∪ Y).card ≤ (X ∪ Y).card + (D \ X).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  refine ⟨hv_le, fun hXC => le_antisymm hv_le ?_⟩
  have hge := Finset.le_sup (f := fun D => p D - (D \ X).card) hXC
  simpa [Finset.sdiff_self] using hge
