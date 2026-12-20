import Mathlib

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz28mShiftOuter : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      let g := fun i => H i i - ∑ j ∈ Finset.univ.erase i, |H i j|
      ∀ (d : Fin n → ℤ) (m : ℤ), 0 < m → (∀ i, |d i| ≤ m) →
      let S := Finset.univ.filter (fun i => |d i| = m)
      let s := fun i => if i ∈ S then (if d i < 0 then (-1 : ℚ) else 1) else 0
      ((m : ℚ) - 1) * (∑ i ∈ S, g i) ≤
        ∑ i, ∑ j, s i * H i j * ((d j : ℚ) - s j)) := by
  classical
  intro n H hsym
  dsimp only
  intro d m hm hd
  let g : Fin n → ℚ := fun i => H i i - ∑ j ∈ Finset.univ.erase i, |H i j|
  let S : Finset (Fin n) := Finset.univ.filter (fun i => |d i| = m)
  let s : Fin n → ℚ := fun i => if i ∈ S then (if d i < 0 then (-1 : ℚ) else 1) else 0
  change ((m : ℚ) - 1) * (∑ i ∈ S, g i) ≤
    ∑ i, ∑ j, s i * H i j * ((d j : ℚ) - s j)
  have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by
    have h1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hs_zero : ∀ i, i ∉ S → s i = 0 := by
    intro i hi
    simp only [s, if_neg hi]
  have hs_val : ∀ i ∈ S, s i = -1 ∨ s i = 1 := by
    intro i hi
    have h1 : s i = if d i < 0 then (-1 : ℚ) else 1 := by simp only [s, if_pos hi]
    rw [h1]
    split_ifs <;> simp
  have hs_abs : ∀ i, |s i| ≤ 1 := by
    intro i
    by_cases hi : i ∈ S
    · rcases hs_val i hi with h | h <;> rw [h] <;> norm_num
    · rw [hs_zero i hi]
      simp
  have hs_sq : ∀ i ∈ S, s i * s i = 1 := by
    intro i hi
    rcases hs_val i hi with h | h <;> rw [h] <;> norm_num
  have hSd : ∀ i ∈ S, |d i| = m := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hdm : ∀ i, |d i| = m → d i = m ∨ d i = -m := by
    intro i hi
    rcases le_or_gt 0 (d i) with hpos | hneg
    · left
      rwa [abs_of_nonneg hpos] at hi
    · right
      rw [abs_of_neg hneg] at hi
      omega
  have hsd : ∀ i ∈ S, s i * (d i : ℚ) = (m : ℚ) := by
    intro i hi
    rcases hdm i (hSd i hi) with h | h
    · have hnot : ¬ (d i < 0) := by omega
      simp only [s, if_pos hi, if_neg hnot]
      rw [h]
      simp
    · have hlt : d i < 0 := by omega
      simp only [s, if_pos hi, if_pos hlt]
      rw [h]
      push_cast
      ring
  have hsd_sub : ∀ i ∈ S, s i * ((d i : ℚ) - s i) = (m : ℚ) - 1 := by
    intro i hi
    rw [mul_sub, hsd i hi, hs_sq i hi]
  have hdb : ∀ j, |(d j : ℚ) - s j| ≤ (m : ℚ) - 1 := by
    intro j
    by_cases hj : j ∈ S
    · have h1 : (d j : ℚ) - s j = s j * ((m : ℚ) - 1) := by
        have h2 : s j * ((d j : ℚ) - s j) = (m : ℚ) - 1 := hsd_sub j hj
        have h3 : s j * (s j * ((d j : ℚ) - s j)) = ((d j : ℚ) - s j) := by
          rw [← mul_assoc, hs_sq j hj, one_mul]
        rw [← h3, h2]
      rw [h1, abs_mul]
      have h4 : |s j| = 1 := by
        rcases hs_val j hj with h | h <;> rw [h] <;> norm_num
      have h5 : |(m : ℚ) - 1| = (m : ℚ) - 1 := abs_of_nonneg hm1
      rw [h4, h5, one_mul]
    · rw [hs_zero j hj, sub_zero]
      have hle := hd j
      have hne : |d j| ≠ m := by
        intro heq
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      have hlt : |d j| < m := lt_of_le_of_ne hle hne
      have hle' : |d j| ≤ m - 1 := by omega
      have hcast : ((|d j| : ℤ) : ℚ) ≤ ((m - 1 : ℤ) : ℚ) := by exact_mod_cast hle'
      rw [Int.cast_abs] at hcast
      push_cast at hcast
      exact hcast
  have hrestrict : ∑ i, ∑ j, s i * H i j * ((d j : ℚ) - s j) =
      ∑ i ∈ S, ∑ j, s i * H i j * ((d j : ℚ) - s j) := by
    refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro i hiU hiS
    apply Finset.sum_eq_zero
    intro j hj
    rw [hs_zero i hiS]
    ring
  have hsplit : ∀ i, ∑ j, s i * H i j * ((d j : ℚ) - s j) =
      s i * H i i * ((d i : ℚ) - s i) +
        ∑ j ∈ Finset.univ.erase i, s i * H i j * ((d j : ℚ) - s j) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => s i * H i j * ((d j : ℚ) - s j)) (Finset.mem_univ i)]
  have hdiag : ∀ i ∈ S, s i * H i i * ((d i : ℚ) - s i) = ((m : ℚ) - 1) * H i i := by
    intro i hi
    calc s i * H i i * ((d i : ℚ) - s i)
        = H i i * (s i * ((d i : ℚ) - s i)) := by ring
      _ = H i i * ((m : ℚ) - 1) := by rw [hsd_sub i hi]
      _ = ((m : ℚ) - 1) * H i i := by ring
  have hterm : ∀ i j, -(((m : ℚ) - 1) * |H i j|) ≤ s i * H i j * ((d j : ℚ) - s j) := by
    intro i j
    have hb := hdb j
    have hsa := hs_abs i
    have habs : |s i * H i j * ((d j : ℚ) - s j)| ≤ |H i j| * ((m : ℚ) - 1) := by
      rw [abs_mul, abs_mul]
      have h1 : |s i| * |H i j| ≤ 1 * |H i j| :=
        mul_le_mul_of_nonneg_right hsa (abs_nonneg _)
      have h2 : |s i| * |H i j| * |(d j : ℚ) - s j| ≤ 1 * |H i j| * ((m : ℚ) - 1) :=
        mul_le_mul h1 hb (abs_nonneg _) (by rw [one_mul]; exact abs_nonneg _)
      calc |s i| * |H i j| * |(d j : ℚ) - s j| ≤ 1 * |H i j| * ((m : ℚ) - 1) := h2
        _ = |H i j| * ((m : ℚ) - 1) := by ring
    have hlow := (abs_le.mp habs).1
    linarith
  have hoff : ∀ i ∈ S, -(((m : ℚ) - 1) * ∑ j ∈ Finset.univ.erase i, |H i j|) ≤
      ∑ j ∈ Finset.univ.erase i, s i * H i j * ((d j : ℚ) - s j) := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j hj
    exact hterm i j
  have hRHS_eq : ∑ i, ∑ j, s i * H i j * ((d j : ℚ) - s j)
      = ∑ i ∈ S, (s i * H i i * ((d i : ℚ) - s i) +
          ∑ j ∈ Finset.univ.erase i, s i * H i j * ((d j : ℚ) - s j)) := by
    rw [hrestrict]
    apply Finset.sum_congr rfl
    intro i hi
    exact hsplit i
  have hgsum : ∑ i ∈ S, g i =
      ∑ i ∈ S, H i i - ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |H i j| := by
    change ∑ i ∈ S, (H i i - ∑ j ∈ Finset.univ.erase i, |H i j|) =
      ∑ i ∈ S, H i i - ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |H i j|
    rw [Finset.sum_sub_distrib]
  calc ((m : ℚ) - 1) * (∑ i ∈ S, g i)
      = ((m : ℚ) - 1) * (∑ i ∈ S, H i i) -
          ((m : ℚ) - 1) * (∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |H i j|) := by
        rw [hgsum, mul_sub]
    _ = (∑ i ∈ S, ((m : ℚ) - 1) * H i i) -
          (∑ i ∈ S, ((m : ℚ) - 1) * ∑ j ∈ Finset.univ.erase i, |H i j|) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (∑ i ∈ S, s i * H i i * ((d i : ℚ) - s i)) +
          (∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, s i * H i j * ((d j : ℚ) - s j)) := by
        have hA : (∑ i ∈ S, ((m : ℚ) - 1) * H i i) =
            ∑ i ∈ S, s i * H i i * ((d i : ℚ) - s i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (hdiag i hi).symm
        have hB : -(∑ i ∈ S, ((m : ℚ) - 1) * ∑ j ∈ Finset.univ.erase i, |H i j|) ≤
            ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, s i * H i j * ((d j : ℚ) - s j) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_le_sum
          intro i hi
          exact hoff i hi
        linarith
    _ = ∑ i ∈ S, (s i * H i i * ((d i : ℚ) - s i) +
          ∑ j ∈ Finset.univ.erase i, s i * H i j * ((d j : ℚ) - s j)) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, s i * H i j * ((d j : ℚ) - s j) := hRHS_eq.symm
