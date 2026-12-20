import Mathlib

theorem Conjectures.Goldbach.Hpz27mBoxPeel : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      (∀ i, (∑ j ∈ Finset.univ.erase i, |H i j|) ≤ H i i) →
      ∀ d : Fin n → ℤ,
      let s := fun i => if d i < 0 then (-1 : ℚ) else if d i = 0 then 0 else 1
      0 ≤ ∑ i, ∑ j, s i * H i j * ((d j : ℚ) - s j)) := by
  classical
  intro n H hsymm hdom d
  dsimp only
  let s : Fin n → ℚ := fun i =>
    if d i < 0 then (-1 : ℚ) else if d i = 0 then 0 else 1
  let r : Fin n → ℚ := fun j => (d j : ℚ) - s j
  change 0 ≤ ∑ i, ∑ j, s i * H i j * r j
  have hs_abs : ∀ i, |s i| ≤ 1 := by
    intro i
    dsimp [s]
    by_cases hneg : d i < 0
    · simp [hneg]
    · by_cases hzero : d i = 0
      · simp [hzero]
      · simp [hneg, hzero]
  have hs_sq : ∀ j, s j ≠ 0 → s j * s j = 1 := by
    intro j hsj
    dsimp [s] at hsj ⊢
    by_cases hneg : d j < 0
    · simp [hneg]
    · by_cases hzero : d j = 0
      · simp [hzero] at hsj
      · have hpos : 0 < d j := by omega
        simp [hneg, hzero]
  have hrem : ∀ j, r j = s j * |r j| := by
    intro j
    dsimp [r, s]
    by_cases hneg : d j < 0
    · have hle : d j ≤ -1 := by omega
      have hcast : (d j : ℚ) ≤ -1 := by exact_mod_cast hle
      have hnonpos : (d j : ℚ) - (-1) ≤ 0 := by linarith
      rw [if_pos hneg, abs_of_nonpos hnonpos]
      ring
    · by_cases hzero : d j = 0
      · simp [hzero]
      · have hpos : 0 < d j := by omega
        have hcast : (1 : ℚ) ≤ d j := by exact_mod_cast hpos
        have hnonneg : 0 ≤ (d j : ℚ) - 1 := by linarith
        rw [if_neg hneg, if_neg hzero, abs_of_nonneg hnonneg]
        ring
  have hcolumn : ∀ j, 0 ≤ s j * ∑ i, s i * H i j := by
    intro j
    by_cases hsj : s j = 0
    · simp [hsj]
    · have hss : s j * s j = 1 := hs_sq j hsj
      calc
        s j * ∑ i, s i * H i j
            = ∑ i, s j * (s i * H i j) := by rw [Finset.mul_sum]
        _ = ∑ i, s j * s i * H j i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hsymm i j]
            ring
        _ = s j * s j * H j j +
              ∑ i ∈ Finset.univ.erase j, s j * s i * H j i := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun i => s j * s i * H j i) (Finset.mem_univ j)]
        _ = H j j +
              ∑ i ∈ Finset.univ.erase j, s j * s i * H j i := by
            rw [hss]
            ring
        _ ≥ H j j - ∑ i ∈ Finset.univ.erase j, |H j i| := by
            have hoff :
                -(∑ i ∈ Finset.univ.erase j, |H j i|) ≤
                  ∑ i ∈ Finset.univ.erase j, s j * s i * H j i := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_le_sum
              intro i hi
              have hprod : |s j * s i * H j i| ≤ |H j i| := by
                rw [abs_mul, abs_mul]
                have hji : |s j| * |s i| ≤ 1 := by
                  calc
                    |s j| * |s i| ≤ 1 * |s i| :=
                      mul_le_mul_of_nonneg_right (hs_abs j) (abs_nonneg _)
                    _ ≤ 1 * 1 :=
                      mul_le_mul_of_nonneg_left (hs_abs i) (by norm_num)
                    _ = 1 := by ring
                calc
                  |s j| * |s i| * |H j i|
                      = (|s j| * |s i|) * |H j i| := by ring
                  _ ≤ 1 * |H j i| :=
                    mul_le_mul_of_nonneg_right hji (abs_nonneg _)
                  _ = |H j i| := by ring
              exact le_trans (neg_le_neg hprod) (neg_abs_le _)
            linarith
        _ ≥ 0 := by
            linarith [hdom j]
  calc
    0 ≤ ∑ j, |r j| * (s j * ∑ i, s i * H i j) := by
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (abs_nonneg _) (hcolumn j)
    _ = ∑ j, (∑ i, s i * H i j) * r j := by
      apply Finset.sum_congr rfl
      intro j hj
      conv_rhs => rw [hrem j]
      ring
    _ = ∑ j, ∑ i, s i * H i j * r j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, s i * H i j * r j := by
      rw [Finset.sum_comm]
