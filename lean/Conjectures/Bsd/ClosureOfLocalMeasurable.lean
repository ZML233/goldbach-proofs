import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

theorem Conjectures.Bsd.ClosureOfLocalMeasurable : (by classical exact ∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {K A : Set X}, IsCompact K → MeasurableSet A → A ⊆ K → ∀ (P : Set X → Prop), P ∅ → (∀ ⦃s t : Set X⦄, MeasurableSet s → MeasurableSet t → Disjoint s t → P s → P t → P (s ∪ t)) → (∀ x ∈ K, ∃ U ∈ nhds x, ∀ ⦃s : Set X⦄, MeasurableSet s → s ⊆ A → s ⊆ U → P s) → P A) := by
  intro X _ _ _ K A hK hA hAK P h0 hU hL
  let Q := fun S : Set X => ∃ U : Set X, S ⊆ U ∧ MeasurableSet U ∧
    ∀ ⦃B : Set X⦄, MeasurableSet B → B ⊆ A → B ⊆ U → P B
  have hq : Q K := by
    refine hK.induction_on (p := Q) ?_ ?_ ?_ ?_
    · refine ⟨∅, Set.Subset.rfl, MeasurableSet.empty, ?_⟩
      intro B _ _ hb
      rwa [Set.subset_empty_iff.mp hb]
    · rintro S T hst ⟨U, ht, hu, h⟩
      exact ⟨U, hst.trans ht, hu, h⟩
    · rintro S T ⟨U, hs, hu, h⟩ ⟨V, ht, hv, k⟩
      refine ⟨U ∪ V, Set.union_subset_union hs ht, hu.union hv, ?_⟩
      intro B hb hba hbc
      have h1 := hb.inter hu
      have h2 := hb.diff hu
      have h3 : B \ U ⊆ V := fun x hx => (hbc hx.1).resolve_left hx.2
      have hp := hU h1 h2 (Set.disjoint_left.mpr fun x hx hy => hy.2 hx.2)
        (h h1 (Set.inter_subset_left.trans hba) Set.inter_subset_right)
        (k h2 (Set.diff_subset.trans hba) h3)
      rwa [Set.inter_union_diff] at hp
    · intro x hx
      obtain ⟨U, hu, h⟩ := hL x hx
      obtain ⟨V, hv, hop, hxv⟩ := mem_nhds_iff.mp hu
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hop.mem_nhds hxv), V, Set.Subset.rfl, hop.measurableSet,
        fun _ hb hba hbu => h hb hba (hbu.trans hv)⟩
  obtain ⟨U, hu, _, h⟩ := hq
  exact h hA Set.Subset.rfl (hAK.trans hu)
