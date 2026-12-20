import Mathlib

theorem Conjectures.Goldbach.Hpz36mClasses : (by
  classical
  exact
    ∀ (H : Finset ℕ) (F G : Finset (Finset ℕ)) (b m : ℕ),
      (∀ X ∈ F, X ⊆ H) → (∀ Y ∈ G, Y ⊆ H) →
      let good := fun D : Finset ℕ => ∀ Y ∈ G, m ≤ (D ∪ Y).card
      ((∃ C : Finset (Finset ℕ), C.card ≤ b ∧ (∀ D ∈ C, D ⊆ H ∧ good D) ∧
        ∀ X ∈ F, ∃ D ∈ C, D ⊆ X) ↔
       (∃ f : Finset ℕ → ℕ, (∀ X ∈ F, f X < b) ∧
         ∀ i ∈ F.image f, good (H.filter (fun q => ∀ X ∈ F, f X = i → q ∈ X))))) := by
  classical
  intro H F G b m _ _ good
  constructor
  · rintro ⟨C, hCb, hCgood, hCcov⟩
    let e : C ≃ Fin C.card := C.equivFin
    let pick : Finset ℕ → Finset ℕ := fun X => if h : X ∈ F then (hCcov X h).choose else ∅
    have hpick_mem : ∀ X ∈ F, pick X ∈ C := by
      intro X hX
      simp only [pick, dif_pos hX]
      exact (hCcov X hX).choose_spec.1
    have hpick_sub : ∀ X ∈ F, pick X ⊆ X := by
      intro X hX
      simp only [pick, dif_pos hX]
      exact (hCcov X hX).choose_spec.2
    let f : Finset ℕ → ℕ := fun X => if h : X ∈ F then (e ⟨pick X, hpick_mem X h⟩).val else 0
    refine ⟨f, ?_, ?_⟩
    · intro X hX
      simp only [f, dif_pos hX]
      exact lt_of_lt_of_le (e ⟨pick X, hpick_mem X hX⟩).isLt hCb
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨X0, hX0F, hfi⟩
      let D := pick X0
      have hDC : D ∈ C := hpick_mem X0 hX0F
      have hDsub : D ⊆ H.filter (fun q => ∀ X ∈ F, f X = i → q ∈ X) := by
        intro q hqD
        refine Finset.mem_filter.mpr ⟨(hCgood D hDC).1 hqD, ?_⟩
        intro X hXF hEq
        have heq_fin : e ⟨pick X, hpick_mem X hXF⟩ = e ⟨D, hDC⟩ := by
          apply Fin.ext
          have h1 : f X = (e ⟨pick X, hpick_mem X hXF⟩).val := by simp only [f, dif_pos hXF]
          have h2 : f X0 = (e ⟨D, hDC⟩).val := by simp only [f, dif_pos hX0F, D]
          omega
        have hpick_eq : pick X = D := congrArg Subtype.val (e.injective heq_fin)
        exact hpick_sub X hXF (hpick_eq ▸ hqD)
      intro Y hY
      exact le_trans ((hCgood D hDC).2 Y hY)
        (Finset.card_le_card (Finset.union_subset_union_left hDsub))
  · rintro ⟨f, hfb, hfgood⟩
    let Dof : ℕ → Finset ℕ := fun i => H.filter (fun q => ∀ X ∈ F, f X = i → q ∈ X)
    let C := (F.image f).image Dof
    refine ⟨C, ?_, ?_, ?_⟩
    · have h1 : C.card ≤ (F.image f).card := Finset.card_image_le
      have h2 : (F.image f).card ≤ (Finset.range b).card := by
        apply Finset.card_le_card
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨X, hXF, rfl⟩
        exact Finset.mem_range.mpr (hfb X hXF)
      rw [Finset.card_range] at h2
      omega
    · intro D hDC
      rcases Finset.mem_image.mp hDC with ⟨i, hi, rfl⟩
      exact ⟨Finset.filter_subset _ _, hfgood i hi⟩
    · intro X hXF
      refine ⟨Dof (f X), Finset.mem_image.mpr ⟨f X, Finset.mem_image.mpr ⟨X, hXF, rfl⟩, rfl⟩, ?_⟩
      intro q hq
      exact (Finset.mem_filter.mp hq).2 X hXF rfl
