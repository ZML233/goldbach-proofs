import Mathlib

theorem Conjectures.Goldbach.Hpz58vDiameter : (by
  classical
  exact
    ∀ (X T : Finset ℕ) (A : ℕ → Finset ℕ) (z : ℕ → ℚ) (H : ℕ),
      T.Nonempty → (∀ t ∈ T, A t ⊆ X) →
      (∀ t ∈ T, ∀ u ∈ T, (A t \ A u).card + (A u \ A t).card ≤ H) →
      ∃ l h : ℚ, l ≤ h ∧ (∀ t ∈ T, l ≤ (∑ i ∈ A t, z i) ∧ (∑ i ∈ A t, z i) ≤ h) ∧
        (h-l)^2 ≤ (H : ℚ) * ∑ i ∈ X, (z i)^2) := by
  classical
  intro X T A z H hT hX hH
  let score t := ∑ i ∈ A t, z i
  obtain ⟨a, ha, lo⟩ := Finset.exists_min_image T score hT
  obtain ⟨b, hb, hi⟩ := Finset.exists_max_image T score hT
  refine ⟨score a, score b, lo b hb, fun t ht => ⟨lo t ht, hi t ht⟩, ?_⟩
  let c (S : Finset ℕ) (i : ℕ) : ℚ := if i ∈ S then 1 else 0
  let v i := c (A b) i - c (A a) i
  have dot (t : ℕ) (ht : t ∈ T) : (∑ i ∈ X, c (A t) i * z i) = score t := by
    simp only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (hX t ht), score]
  have delta : (∑ i ∈ X, v i * z i) = score b - score a := by
    simp only [v, sub_mul, Finset.sum_sub_distrib, dot b hb, dot a ha]
  have count (S : Finset ℕ) (hs : S ⊆ X) : (∑ i ∈ X, c S i) = (S.card : ℚ) := by
    unfold c
    rw [Finset.sum_ite_mem X S (fun _ => (1 : ℚ)), Finset.inter_eq_right.mpr hs]
    simp
  -- The squared coefficient counts exactly the two disjoint differences.
  have sqv (i : ℕ) : (v i)^2 = c (A b \ A a) i + c (A a \ A b) i := by
    by_cases h₁ : i ∈ A b <;> by_cases h₂ : i ∈ A a <;> norm_num [v, c, h₁, h₂]
  have bound : (∑ i ∈ X, (v i)^2) ≤ (H : ℚ) := by
    simp only [sqv, Finset.sum_add_distrib]
    rw [count _ (Finset.sdiff_subset.trans (hX b hb)),
        count _ (Finset.sdiff_subset.trans (hX a ha))]
    exact_mod_cast hH b hb a ha
  rw [← delta]
  exact (Finset.sum_mul_sq_le_sq_mul_sq X v z).trans
    (mul_le_mul_of_nonneg_right bound (Finset.sum_nonneg fun _ _ => sq_nonneg _))
