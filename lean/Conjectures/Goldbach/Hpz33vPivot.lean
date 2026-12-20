import Mathlib

theorem Conjectures.Goldbach.Hpz33vPivot : (by
  classical
  exact
    ∀ (F : Finset (Finset ℕ)) (A : Finset ℕ) (n : ℕ), A ∈ F →
      let ok := fun (G : Finset (Finset ℕ)) (r : ℕ) =>
        ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ X ∈ G, (S ∩ X).Nonempty
      (ok F (n+1) ↔ ∃ i ∈ A, ok (F.filter (fun X => i ∉ X)) n)) := by
  intro F A n hA
  dsimp only
  constructor
  · rintro ⟨S, hcard, hhit⟩
    obtain ⟨i, hi⟩ := hhit A hA
    rw [Finset.mem_inter] at hi
    obtain ⟨hiS, hiA⟩ := hi
    refine ⟨i, hiA, S.erase i, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hiS]
      omega
    · intro X hX
      rw [Finset.mem_filter] at hX
      obtain ⟨hXF, hiX⟩ := hX
      obtain ⟨x, hx⟩ := hhit X hXF
      rw [Finset.mem_inter] at hx
      obtain ⟨hxS, hxX⟩ := hx
      have hxi : x ≠ i := by
        rintro rfl
        exact hiX hxX
      exact ⟨x, by rw [Finset.mem_inter, Finset.mem_erase]; exact ⟨⟨hxi, hxS⟩, hxX⟩⟩
  · rintro ⟨i, hiA, S, hcard, hhit⟩
    refine ⟨insert i S, ?_, ?_⟩
    · have := Finset.card_insert_le i S
      omega
    · intro X hXF
      by_cases hiX : i ∈ X
      · exact ⟨i, by rw [Finset.mem_inter]; exact ⟨Finset.mem_insert_self i S, hiX⟩⟩
      · have hXf : X ∈ F.filter (fun X => i ∉ X) := Finset.mem_filter.mpr ⟨hXF, hiX⟩
        obtain ⟨x, hx⟩ := hhit X hXf
        rw [Finset.mem_inter] at hx
        obtain ⟨hxS, hxX⟩ := hx
        exact ⟨x, by rw [Finset.mem_inter]; exact ⟨Finset.mem_insert_of_mem hxS, hxX⟩⟩
