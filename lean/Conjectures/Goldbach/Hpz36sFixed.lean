import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

theorem Conjectures.Goldbach.Hpz36sFixed : (by
  classical
  exact
    ∀ (T X : Finset ℕ) (A : ℕ → Finset ℕ) (b m : ℕ),
      (∀ t ∈ T, t < m) →
      let fail := fun D : Finset ℕ =>
        (insert m (T.filter (fun t => Disjoint (X \ D) (A t)))).min' (Finset.insert_nonempty _ _)
      let L := (insert m (T.filter (fun t => (X ∩ A t).card ≤ b))).min' (Finset.insert_nonempty _ _)
      (∀ D ⊆ X, D.card ≤ b → L ≤ fail D) ∧
        ∃ D ⊆ X, D.card ≤ b ∧ fail D = L) := by
  classical
  intro T X A b m _ fail L
  have hle : ∀ D ⊆ X, D.card ≤ b → L ≤ fail D := by
    intro D _ hDb
    apply Finset.min'_le
    have hmem : fail D ∈ insert m (T.filter (fun t => Disjoint (X \ D) (A t))) :=
      Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with hEq | hFilt
    · rw [hEq]
      exact Finset.mem_insert_self m _
    · obtain ⟨htT, hdisj⟩ := Finset.mem_filter.mp hFilt
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨htT, ?_⟩)
      have hsub : X ∩ A (fail D) ⊆ D := by
        intro x hx
        obtain ⟨hxX, hxA⟩ := Finset.mem_inter.mp hx
        by_contra hxD
        exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxX, hxD⟩) hxA
      exact le_trans (Finset.card_le_card hsub) hDb
  refine ⟨hle, ?_⟩
  have hLmem : L ∈ insert m (T.filter (fun t => (X ∩ A t).card ≤ b)) :=
    Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hLmem with hLm | hLFilt
  · refine ⟨∅, Finset.empty_subset X, Nat.zero_le b, ?_⟩
    apply le_antisymm
    · rw [hLm]
      exact Finset.min'_le _ _ (Finset.mem_insert_self m _)
    · exact hle ∅ (Finset.empty_subset X) (Nat.zero_le b)
  · obtain ⟨hLT, hLcard⟩ := Finset.mem_filter.mp hLFilt
    refine ⟨X ∩ A L, Finset.inter_subset_left, hLcard, ?_⟩
    apply le_antisymm
    · apply Finset.min'_le
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hLT, ?_⟩)
      rw [Finset.disjoint_left]
      intro x hx hxA
      have hx' := Finset.mem_sdiff.mp hx
      exact hx'.2 (Finset.mem_inter.mpr ⟨hx'.1, hxA⟩)
    · exact hle (X ∩ A L) Finset.inter_subset_left hLcard
