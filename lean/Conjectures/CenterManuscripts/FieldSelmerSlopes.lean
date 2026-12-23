import Mathlib

theorem Conjectures.CenterManuscripts.FieldSelmerSlopes : (by
  classical
  exact ∀ (r : ℕ) (a b : ℕ → ℕ → ℕ), (∀ p, Monotone (a p)) → (∀ p, Monotone (b p)) → (∀ p, ∃ C, ∀ j, a p j ≤ C) → (∃ p, Nat.Prime p ∧ ∃ C, ∀ j, b p j ≤ C) → (let s := fun p j => j*r + a p j + b p j; (∀ p j, r ≤ s p (j+1) - s p j) ∧ ∃ p, Nat.Prime p ∧ ∃ N, ∀ j ≥ N, s p (j+1) - s p j = r)) := by
  classical
  intro r a b ha hb hba hbp
  have hev_const : ∀ (f : ℕ → ℕ), Monotone f → (∃ C, ∀ j, f j ≤ C) → ∃ N, ∀ j ≥ N, f j = f N := by
    rintro f hf ⟨C, hC⟩
    let S := (Finset.range (C + 1)).filter (fun m => ∃ j, f j = m)
    have hmemN : ∀ j, f j ∈ S := by
      intro j
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hC j)), ⟨j, rfl⟩⟩
    have hSne : S.Nonempty := ⟨f 0, hmemN 0⟩
    obtain ⟨j0, hj0⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    refine ⟨j0, ?_⟩
    intro j hj
    apply le_antisymm _ (hf hj)
    have hle : f j ≤ S.max' hSne := Finset.le_max' S (f j) (hmemN j)
    rwa [← hj0] at hle
  obtain ⟨p, hp, Cb, hCb⟩ := hbp
  obtain ⟨Na, hNa⟩ := hev_const (a p) (ha p) (hba p)
  obtain ⟨Nb, hNb⟩ := hev_const (b p) (hb p) ⟨Cb, hCb⟩
  refine ⟨?_, p, hp, max Na Nb, ?_⟩
  · intro q j
    dsimp only
    have h1 : a q j ≤ a q (j + 1) := ha q (Nat.le_succ j)
    have h2 : b q j ≤ b q (j + 1) := hb q (Nat.le_succ j)
    apply Nat.le_sub_of_add_le
    nlinarith [h1, h2]
  · intro j hj
    dsimp only
    have hj1 : max Na Nb ≤ j := hj
    have hja1 : a p (j + 1) = a p j := by rw [hNa (j + 1) (by omega), hNa j (by omega)]
    have hjb1 : b p (j + 1) = b p j := by rw [hNb (j + 1) (by omega), hNb j (by omega)]
    rw [hja1, hjb1]
    have hmul : (j + 1) * r = j * r + r := by ring
    omega
