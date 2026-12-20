import Mathlib.Data.Finset.Card

private lemma exists_min_nat (F : Finset (Finset ℕ)) (f : Finset ℕ → ℕ) (hF : F.Nonempty) :
    ∃ X ∈ F, ∀ Y ∈ F, f X ≤ f Y := by
  classical
  induction F using Finset.induction_on with
  | empty => simp at hF
  | @insert A s hAs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨A, Finset.mem_singleton_self A, fun Y hY => by
        rw [Finset.mem_singleton.mp hY]⟩
    · obtain ⟨X, hXs, hXmin⟩ := ih hs
      by_cases h : f A ≤ f X
      · refine ⟨A, Finset.mem_insert_self A s, fun Y hY => ?_⟩
        rcases Finset.mem_insert.mp hY with rfl | hYs
        · exact le_rfl
        · exact le_trans h (hXmin Y hYs)
      · refine ⟨X, Finset.mem_insert_of_mem hXs, fun Y hY => ?_⟩
        rcases Finset.mem_insert.mp hY with rfl | hYs
        · omega
        · exact hXmin Y hYs

private lemma adjacent_of_subset (F : Finset (Finset ℕ)) (D E : Finset ℕ) (hF : F.Nonempty)
    (hDE : D ⊆ E) (hED : (E \ D).card ≤ 1) :
    ∃ X ∈ F, ∀ Y ∈ F, (X \ D).card ≤ (Y \ D).card ∧ (X \ E).card ≤ (Y \ E).card := by
  classical
  have hle : ∀ X : Finset ℕ, (X \ E).card ≤ (X \ D).card := fun X =>
    Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hDE)
  have hstep : ∀ X : Finset ℕ, (X \ D).card ≤ (X \ E).card + 1 := by
    intro X
    have hsub : X \ D ⊆ (X \ E) ∪ (E \ D) := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases haE : a ∈ E
      · exact Or.inr ⟨haE, ha.2⟩
      · exact Or.inl ⟨ha.1, haE⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (X \ E) (E \ D)
    omega
  obtain ⟨XD, hXDF, hXDmin⟩ := exists_min_nat F (fun X => (X \ D).card) hF
  obtain ⟨XE, hXEF, hXEmin⟩ := exists_min_nat F (fun X => (X \ E).card) hF
  by_cases hdrop : (XE \ E).card < (XD \ D).card
  · refine ⟨XE, hXEF, fun Y hYF => ⟨?_, hXEmin Y hYF⟩⟩
    have h1 := hstep XE
    have h2 := hXDmin Y hYF
    omega
  · refine ⟨XD, hXDF, fun Y hYF => ⟨hXDmin Y hYF, ?_⟩⟩
    have h1 := hle XD
    have h2 := hXEmin Y hYF
    omega

theorem Conjectures.Goldbach.Hpz35aAdjacent : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (D E : Finset ℕ), F.Nonempty →
      (D \ E).card + (E \ D).card ≤ 1 →
      ∃ X ∈ F, ∀ Y ∈ F, (X \ D).card ≤ (Y \ D).card ∧ (X \ E).card ≤ (Y \ E).card) := by
  classical
  intro F D E hF hcard
  by_cases hDE0 : (D \ E).card = 0
  · have hDE : D ⊆ E := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hDE0)
    exact adjacent_of_subset F D E hF hDE (by omega)
  · have hED0 : (E \ D).card = 0 := by omega
    have hED : E ⊆ D := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hED0)
    obtain ⟨X, hXF, hX⟩ := adjacent_of_subset F E D hF hED (by omega)
    exact ⟨X, hXF, fun Y hYF => ⟨(hX Y hYF).2, (hX Y hYF).1⟩⟩
