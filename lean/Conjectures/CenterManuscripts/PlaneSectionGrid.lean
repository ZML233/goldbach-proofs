import Mathlib

theorem Conjectures.CenterManuscripts.PlaneSectionGrid : (by
  classical
  exact let K := AlgebraicClosure ℚ; ∀ (n : ℕ) (S : Finset (Fin n → K)), (∀ s ∈ S, s ≠ 0) → ∃ x : Fin n → ℕ, (∀ i, x i ≤ S.card) ∧ ∀ s ∈ S, (∑ i, s i * (x i : K)) ≠ 0) := by
  classical
  intro K n S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · subst S
      exact ⟨fun _ => 0, by simp⟩
    have he : ∃ j, a j ≠ 0 := by
      by_contra! hh
      exact hS a ha (funext hh)
    obtain ⟨j,hj⟩ := he
    let T := S.filter fun s => s j = 0
    have ht : T ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun H => hj ?_⟩
      exact (Finset.mem_filter.mp (H ha)).2
    obtain ⟨y,hy,hy'⟩ := ih T ht (fun s hs => hS s (ht.1 hs))
    let B := fun s : Fin n → K => ∑ i ∈ Finset.univ.erase j, s i * (y i : K)
    let bad := fun s : Fin n → K => Function.invFun (fun t : ℕ => (t : K)) (-B s / s j)
    have hcard : (S.image bad).card < (Finset.range (S.card+1)).card := by
      rw [Finset.card_range]
      exact Nat.lt_succ_of_le Finset.card_image_le
    obtain ⟨t, ht1, ht2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Function.update y j t, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst i
        simpa using (Nat.le_of_lt_succ (Finset.mem_range.mp ht1))
      · rw [Function.update_of_ne hi]
        exact (hy i).trans (Finset.card_le_card ht.1)
    intro s hs hzero
    have hz : B s + s j * (t : K) = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Function.update_self] at hzero
      refine Eq.trans (congrArg (fun b => b + s j * (t : K)) ?_) hzero
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    by_cases h : s j = 0
    · apply hy' s (Finset.mem_filter.mpr ⟨hs,h⟩)
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), h, zero_mul, add_zero]
      simpa only [h, zero_mul, add_zero] using hz
    · apply ht2
      apply Finset.mem_image.mpr
      refine ⟨s, hs, ?_⟩
      have hh : -B s / s j = (t : K) := by
        apply (div_eq_iff h).mpr
        linear_combination -hz
      unfold bad
      rw [hh]
      exact Function.leftInverse_invFun (show Function.Injective (fun t : ℕ => (t : K)) from Nat.cast_injective) t
