import Mathlib

theorem Conjectures.Goldbach.Hpz27vRepairThin : (by
  classical
  exact
    ∀ (X : Finset ℕ) (T : Finset (Finset ℕ)),
      (∀ e ∈ T, e ⊆ X ∧ e.card ≤ 2) →
      let cost := fun U : Finset (Finset ℕ) => U.card + (X \ U.biUnion id).card
      ∀ U ⊆ T, ∃ V ⊆ U, cost V ≤ cost U ∧
        (∀ e ∈ V, e.card = 2) ∧
        (∀ e ∈ V, ∀ f ∈ V, e ≠ f → Disjoint e f) ∧
        cost V + V.card = X.card) := by
  classical
  intro X T hT cost U hU
  have aux : ∃ V ⊆ U, (U.biUnion id).card ≤ U.card + V.card ∧
      (∀ e ∈ V, e.card = 2) ∧
      (∀ e ∈ V, ∀ f ∈ V, e ≠ f → Disjoint e f) := by
    induction U using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | @insert e U he ih =>
      obtain ⟨V, hv, hcard, htwo, hd⟩ := ih (fun i hi => hU (Finset.mem_insert_of_mem hi))
      have he2 := (hT e (hU (Finset.mem_insert_self _ _))).2
      have hc := Finset.card_union_add_card_inter e (U.biUnion id)
      by_cases h : e.card = 2 ∧ Disjoint e (U.biUnion id)
      · refine ⟨insert e V, Finset.insert_subset_insert e hv, ?_, ?_, ?_⟩
        · rw [Finset.biUnion_insert, Finset.card_insert_of_notMem he,
            Finset.card_insert_of_notMem (show e ∉ V from fun hm => he (hv hm))]
          change (e ∪ U.biUnion id).card ≤ _
          have := h.1
          omega
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact h.1
          · exact htwo f hf
        · have dis : ∀ f ∈ V, Disjoint e f := by
            intro f hf
            exact Disjoint.mono_right (show f ⊆ U.biUnion id from
              fun j hj => Finset.mem_biUnion.mpr ⟨f, hv hf, hj⟩) h.2
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with ha | ha
          · subst a
            exact dis b ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hab))
          · rcases Finset.mem_insert.mp hb with hb | hb
            · subst b
              exact (dis a ha).symm
            · exact hd a ha b hb hab
      · refine ⟨V, fun i hi => Finset.mem_insert_of_mem (hv hi), ?_, htwo, hd⟩
        rw [Finset.biUnion_insert, Finset.card_insert_of_notMem he]
        change (e ∪ U.biUnion id).card ≤ _
        by_cases h2 : e.card = 2
        · have hi : 0 < (e ∩ U.biUnion id).card := by
            by_contra hn
            have hz := Finset.card_eq_zero.mp (show (e ∩ U.biUnion id).card = 0 by omega)
            exact h ⟨h2, Finset.disjoint_iff_inter_eq_empty.mpr hz⟩
          omega
        · omega
  obtain ⟨V,hv,hcard,htwo,hd⟩ := aux
  have sub : ∀ W ⊆ T, Finset.biUnion W id ⊆ X := by
    intro W hw i hi
    obtain ⟨e,he,hem⟩ := Finset.mem_biUnion.mp hi
    exact (hT e (hw he)).1 hem
  have cv : (V.biUnion id).card = V.card * 2 := by
    rw [Finset.card_biUnion]
    · calc
        _ = ∑ _e ∈ V, (2 : ℕ) := Finset.sum_congr rfl (fun e he => htwo e he)
        _ = _ := by simp
    · intro e he f hf hne
      exact hd e he f hf hne
  have sv := sub V (Finset.Subset.trans hv hU)
  have le := Finset.card_le_card sv
  refine ⟨V,hv,?_,htwo,hd,?_⟩
  · dsimp only [cost]
    rw [Finset.card_sdiff_of_subset sv, Finset.card_sdiff_of_subset (sub U hU)]
    omega
  · dsimp only [cost]
    rw [Finset.card_sdiff_of_subset sv]
    omega
