import Mathlib

theorem Conjectures.Goldbach.BsdClosurePlaceExistsIntegralPrimitive : (by classical exact ∀ (K : Type*) [Field K] [NumberField K], ∃ t : NumberField.RingOfIntegers K, (t : K) ≠ 0 ∧ IntermediateField.adjoin ℚ {(t : K)} = ⊤) := by
  classical
  intro K _ _
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  by_cases h : a = 0
  · refine ⟨1, by simp, top_unique ?_⟩
    have h0 : (0 : K) ∈ IntermediateField.adjoin ℚ ({(1 : K)} : Set K) := zero_mem _
    calc ⊤ = IntermediateField.adjoin ℚ ({(0 : K)} : Set K) := by rw [← ha, h]
      _ ≤ IntermediateField.adjoin ℚ ({(1 : K)} : Set K) := IntermediateField.adjoin_simple_le_iff.mpr h0
  · have halg : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ a).isAlgebraic
    obtain ⟨n, hn, hi⟩ := halg.exists_integral_multiple
    have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
    refine ⟨⟨n • a, hi⟩, ?_, ?_⟩
    · change (n • a : K) ≠ 0
      have hna : n • a = (n : K) * a := by rw [zsmul_eq_mul]
      rw [hna]
      exact mul_ne_zero hn' h
    · change IntermediateField.adjoin ℚ ({(n • a : K)} : Set K) = ⊤
      have hna : n • a = (n : K) * a := by rw [zsmul_eq_mul]
      rw [hna]
      apply top_unique
      rw [← ha, IntermediateField.adjoin_simple_le_iff]
      simpa only [mul_div_cancel_left₀ a hn'] using
        IntermediateField.div_mem (S := IntermediateField.adjoin ℚ ({(n : K) * a} : Set K))
          (IntermediateField.mem_adjoin_simple_self ℚ ((n : K) * a)) (IntermediateField.intCast_mem _ n)
