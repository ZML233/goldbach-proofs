import Mathlib

theorem Conjectures.Goldbach.Hpz62vGlue : (by
  classical
  exact
    ∀ (I : Finset ℕ) (c : ℕ → ℕ → ℚ),
      let valid := fun (p q : ℕ → ℚ) (M : ℕ → ℕ → ℚ) =>
        (∀ i ∈ I, ∀ j ∈ I, 0 ≤ M i j) ∧
        (∀ i ∈ I, (∑ j ∈ I, M i j) ≤ p i) ∧
        (∀ j ∈ I, (∑ i ∈ I, M i j) ≤ q j)
      let cost := fun (p q : ℕ → ℚ) (M : ℕ → ℕ → ℚ) =>
        (∑ i ∈ I, (p i + q i)) - ∑ i ∈ I, ∑ j ∈ I, (2 - c i j) * M i j
      (∀ i ∈ I, c i i = 0) →
      (∀ i ∈ I, ∀ j ∈ I, 0 ≤ c i j ∧ c i j ≤ 1) →
      (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, c i k ≤ c i j + c j k) →
      ∀ (p q r : ℕ → ℚ) (M N : ℕ → ℕ → ℚ), valid p q M → valid q r N →
        let U := fun i k => ∑ j ∈ I, M i j * N j k / q j
        valid p r U ∧ cost p r U ≤ cost p q M + cost q r N) := by
  intro I c valid cost _ hc01 htri p q r M N hM hN U
  rcases hM with ⟨hM0, hMp, hMq⟩
  rcases hN with ⟨hN0, hNq, hNr⟩
  have hq_nonneg : ∀ j ∈ I, 0 ≤ q j := fun j hj =>
    le_trans (Finset.sum_nonneg fun i hi => hM0 i hi j hj) (hMq j hj)
  have hM_zero : ∀ j ∈ I, q j = 0 → ∀ i ∈ I, M i j = 0 := by
    intro j hj hqj i hi
    have hsum0 : ∑ i' ∈ I, M i' j = 0 :=
      le_antisymm (hqj ▸ hMq j hj) (Finset.sum_nonneg fun i' hi' => hM0 i' hi' j hj)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i' hi' => hM0 i' hi' j hj).1 hsum0 i hi
  have hN_zero : ∀ j ∈ I, q j = 0 → ∀ k ∈ I, N j k = 0 := by
    intro j hj hqj k hk
    have hsum0 : ∑ k' ∈ I, N j k' = 0 :=
      le_antisymm (hqj ▸ hNq j hj) (Finset.sum_nonneg fun k' hk' => hN0 j hj k' hk')
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k' hk' => hN0 j hj k' hk').1 hsum0 k hk
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi k hk
    exact Finset.sum_nonneg fun j hj =>
      div_nonneg (mul_nonneg (hM0 i hi j hj) (hN0 j hj k hk)) (hq_nonneg j hj)
  · intro i hi
    calc
      ∑ k ∈ I, U i k
          = ∑ k ∈ I, ∑ j ∈ I, M i j * N j k / q j := rfl
      _ = ∑ j ∈ I, ∑ k ∈ I, M i j * N j k / q j := Finset.sum_comm
      _ = ∑ j ∈ I, M i j * ((∑ k ∈ I, N j k) / q j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← Finset.sum_div, ← Finset.mul_sum]
            ring
      _ ≤ ∑ j ∈ I, M i j * 1 := by
            refine Finset.sum_le_sum fun j hj => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hM0 i hi j hj)
            by_cases hqj : q j = 0
            · simp [hqj]
            · have hqpos : 0 < q j := lt_of_le_of_ne (hq_nonneg j hj) (Ne.symm hqj)
              exact (div_le_one hqpos).2 (hNq j hj)
      _ = ∑ j ∈ I, M i j := by simp
      _ ≤ p i := hMp i hi
  · intro k hk
    calc
      ∑ i ∈ I, U i k
          = ∑ i ∈ I, ∑ j ∈ I, M i j * N j k / q j := rfl
      _ = ∑ j ∈ I, ∑ i ∈ I, M i j * N j k / q j := Finset.sum_comm
      _ = ∑ j ∈ I, ((∑ i ∈ I, M i j) / q j) * N j k := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← Finset.sum_div, ← Finset.sum_mul]
            ring
      _ ≤ ∑ j ∈ I, 1 * N j k := by
            refine Finset.sum_le_sum fun j hj => ?_
            refine mul_le_mul_of_nonneg_right ?_ (hN0 j hj k hk)
            by_cases hqj : q j = 0
            · simp [hqj]
            · have hqpos : 0 < q j := lt_of_le_of_ne (hq_nonneg j hj) (Ne.symm hqj)
              exact (div_le_one hqpos).2 (hMq j hj)
      _ = ∑ j ∈ I, N j k := by simp
      _ ≤ r k := hNr k hk
  · have hmain :
        ∑ j ∈ I, ((∑ i ∈ I, (2 - c i j) * M i j) + ∑ k ∈ I, (2 - c j k) * N j k) ≤
          ∑ j ∈ I, (2 * q j + ∑ i ∈ I, ∑ k ∈ I, (2 - c i k) * (M i j * N j k / q j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hqj : q j = 0
      · have h1 : ∑ i ∈ I, (2 - c i j) * M i j = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [hM_zero j hj hqj i hi]
        have h2 : ∑ k ∈ I, (2 - c j k) * N j k = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [hN_zero j hj hqj k hk]
        have h3 : ∑ i ∈ I, ∑ k ∈ I, (2 - c i k) * (M i j * N j k / q j) = 0 :=
          Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k hk => by
            simp [hM_zero j hj hqj i hi]
        rw [h1, h2, h3, hqj]
        norm_num
      · have hqpos : 0 < q j := lt_of_le_of_ne (hq_nonneg j hj) (Ne.symm hqj)
        set A : ℚ := ∑ i ∈ I, M i j
        set B : ℚ := ∑ k ∈ I, N j k
        set X : ℚ := ∑ i ∈ I, (2 - c i j) * M i j
        set Y : ℚ := ∑ k ∈ I, (2 - c j k) * N j k
        have htri_sum :
            ∑ i ∈ I, ∑ k ∈ I, (2 - c i j - c j k) * (M i j * N j k / q j) ≤
              ∑ i ∈ I, ∑ k ∈ I, (2 - c i k) * (M i j * N j k / q j) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
          refine mul_le_mul_of_nonneg_right ?_
            (div_nonneg (mul_nonneg (hM0 i hi j hj) (hN0 j hj k hk)) hqpos.le)
          linarith [htri i hi j hj k hk]
        have hfac :
            ∑ i ∈ I, ∑ k ∈ I, (2 - c i j - c j k) * (M i j * N j k / q j) =
              (X * B + A * Y - 2 * A * B) / q j := by
          have hpt : ∀ i k,
              (2 - c i j - c j k) * (M i j * N j k / q j) =
                (((2 - c i j) * M i j) * N j k + M i j * ((2 - c j k) * N j k) -
                  2 * M i j * N j k) / q j := by
            intro i k; ring
          simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have h1 : (∑ i ∈ I, ∑ k ∈ I, ((2 - c i j) * M i j) * N j k) = X * B := by
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
          have h2 : (∑ i ∈ I, ∑ k ∈ I, M i j * ((2 - c j k) * N j k)) = A * Y := by
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
          have h3 : (∑ i ∈ I, ∑ k ∈ I, 2 * M i j * N j k) = 2 * A * B := by
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [h1, h2, h3]
        have hX : X ≤ 2 * A := by
          rw [show 2 * A = ∑ i ∈ I, 2 * M i j from Finset.mul_sum ..]
          refine Finset.sum_le_sum fun i hi => ?_
          have hc : 0 ≤ c i j := (hc01 i hi j hj).1
          nlinarith [hM0 i hi j hj]
        have hY : Y ≤ 2 * B := by
          rw [show 2 * B = ∑ k ∈ I, 2 * N j k from Finset.mul_sum ..]
          refine Finset.sum_le_sum fun k hk => ?_
          have hc : 0 ≤ c j k := (hc01 j hj k hk).1
          nlinarith [hN0 j hj k hk]
        have hA : A ≤ q j := hMq j hj
        have hB : B ≤ q j := hNq j hj
        have hmul : (X + Y) * q j ≤ 2 * q j * q j + (X * B + A * Y - 2 * A * B) := by
          nlinarith [
            mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB),
            mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hX),
            mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hY)]
        have hdiv : X + Y ≤ (2 * q j * q j + (X * B + A * Y - 2 * A * B)) / q j :=
          (le_div_iff₀ hqpos).2 hmul
        have hrew :
            (2 * q j * q j + (X * B + A * Y - 2 * A * B)) / q j =
              2 * q j + (X * B + A * Y - 2 * A * B) / q j := by
          field_simp
        linarith
    have hsplit :
        ∑ j ∈ I, ((∑ i ∈ I, (2 - c i j) * M i j) + ∑ k ∈ I, (2 - c j k) * N j k) =
          (∑ i ∈ I, ∑ j ∈ I, (2 - c i j) * M i j) +
            (∑ j ∈ I, ∑ k ∈ I, (2 - c j k) * N j k) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hsplitR :
        ∑ j ∈ I, (2 * q j + ∑ i ∈ I, ∑ k ∈ I, (2 - c i k) * (M i j * N j k / q j)) =
          2 * (∑ j ∈ I, q j) + ∑ i ∈ I, ∑ k ∈ I, (2 - c i k) * U i k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      calc
        ∑ j ∈ I, ∑ i ∈ I, ∑ k ∈ I, (2 - c i k) * (M i j * N j k / q j)
            = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (2 - c i k) * (M i j * N j k / q j) := Finset.sum_comm
        _ = ∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ I, (2 - c i k) * (M i j * N j k / q j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ I, ∑ k ∈ I, (2 - c i k) * U i k := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              exact (Finset.mul_sum ..).symm
    have hpq : ∑ i ∈ I, (p i + q i) = (∑ i ∈ I, p i) + ∑ i ∈ I, q i := Finset.sum_add_distrib
    have hqr : ∑ j ∈ I, (q j + r j) = (∑ j ∈ I, q j) + ∑ j ∈ I, r j := Finset.sum_add_distrib
    have hpr : ∑ i ∈ I, (p i + r i) = (∑ i ∈ I, p i) + ∑ i ∈ I, r i := Finset.sum_add_distrib
    dsimp [cost]
    linarith
