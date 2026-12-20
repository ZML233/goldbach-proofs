import Mathlib

theorem Conjectures.Goldbach.Hpz37sErase : (by
  classical
  exact
    ∀ (T : Finset ℕ) (A : ℕ → Finset ℤ) (D : Finset ℤ),
      let lost := fun E : Finset ℤ => T.filter (fun t => A t ⊆ E)
      ∃ S ⊆ lost D, S.card ≤ D.card ∧ S.biUnion A ⊆ D ∧ lost (S.biUnion A) = lost D) := by
  classical
  intro T A D lost
  let B := (lost D).biUnion A
  have bd : B ⊆ D := by
    intro z hz
    obtain ⟨t,ht,hz⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp ht).2 hz
  have cover : ∀ z ∈ B, ∃ t ∈ lost D, z ∈ A t := fun _ hz => Finset.mem_biUnion.mp hz
  choose! f hf hg using cover
  have sub : B.image f ⊆ lost D := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact hf z hz
  have eq : (B.image f).biUnion A = B := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨t,ht,hz⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨t,sub ht,hz⟩
    · exact fun z hz => Finset.mem_biUnion.mpr ⟨f z,Finset.mem_image_of_mem f hz,hg z hz⟩
  refine ⟨B.image f, sub, Finset.card_image_le.trans (Finset.card_le_card bd), ?_⟩
  rw [eq]
  refine ⟨bd, ?_⟩
  ext t
  simp only [lost, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, fun _ hz => bd (h.2 hz)⟩,
    fun h => ⟨h.1, fun _ hz => Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr h,hz⟩⟩⟩
