import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz62sScale : ((by
  classical
  exact
    ∀ (n : ℕ) (E : Fin n → Fin n → ℝ) (b d : Fin n → ℝ),
      (∀ i j, E i j = E j i) → (∀ i, 0 < b i) →
      let r := fun i => (∑ j, |E i j| * b j) / b i
      let U := ∑ i, r i * (d i)^2
      |∑ i, ∑ j, E i j * d i * d j| ≤ U ∧
      2 * (U - ∑ i, ∑ j, |E i j * d i * d j|) =
        ∑ i, ∑ j, |E i j| * b i * b j * (|d i| / b i - |d j| / b j)^2)) := by
  intro n E b d hE hb
  dsimp only
  set U : ℝ := ∑ i, ((∑ j, |E i j| * b j) / b i) * (d i)^2 with hU
  have hterm : ∀ i j : Fin n,
      2 * (|E i j| * |d i| * |d j|) ≤
        |E i j| * b j / b i * (d i)^2 + |E i j| * b i / b j * (d j)^2 := by
    intro i j
    have hbi := hb i
    have hbj := hb j
    have hsq : 0 ≤ |E i j| * (b j * |d i| - b i * |d j|)^2 := by positivity
    have hsq2 : (b j * |d i| - b i * |d j|)^2
        = b j^2 * (d i)^2 - 2 * b i * b j * (|d i| * |d j|) + b i^2 * (d j)^2 := by
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have hpoly : 0 ≤ |E i j| * (b j^2 * (d i)^2 - 2 * b i * b j * (|d i| * |d j|) + b i^2 * (d j)^2) := by
      rw [← hsq2]
      exact hsq
    have hR : |E i j| * b j / b i * (d i)^2 + |E i j| * b i / b j * (d j)^2
        = (|E i j| * b j^2 * (d i)^2 + |E i j| * b i^2 * (d j)^2) / (b i * b j) := by
      field_simp
    rw [hR, le_div_iff₀ (by positivity : (0:ℝ) < b i * b j)]
    nlinarith [hpoly]
  have hA : (∑ i, ∑ j, |E i j| * b j / b i * (d i)^2) = U := by
    rw [hU]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div, Finset.sum_mul]
  have hB : (∑ i, ∑ j, |E i j| * b i / b j * (d j)^2) = U := by
    rw [hU, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hsym : (∑ i, |E i j| * b i) = ∑ i, |E j i| * b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hE i j]
    rw [← hsym, Finset.sum_div, Finset.sum_mul]
  have hSle : ∑ i, ∑ j, |E i j| * |d i| * |d j| ≤ U := by
    have hbig : 2 * (∑ i, ∑ j, |E i j| * |d i| * |d j|) ≤ 2 * U := by
      calc 2 * (∑ i, ∑ j, |E i j| * |d i| * |d j|)
          = ∑ i, ∑ j, 2 * (|E i j| * |d i| * |d j|) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
          _ ≤ ∑ i, ∑ j, (|E i j| * b j / b i * (d i)^2 + |E i j| * b i / b j * (d j)^2) := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              exact hterm i j
          _ = 2 * U := by
              simp only [Finset.sum_add_distrib]
              rw [hA, hB]
              ring
    linarith
  constructor
  · calc |∑ i, ∑ j, E i j * d i * d j|
        ≤ ∑ i, |∑ j, E i j * d i * d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |E i j * d i * d j| := by
          apply Finset.sum_le_sum
          intro i _
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j, |E i j| * |d i| * |d j| := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simp only [abs_mul]
      _ ≤ U := hSle
  · have hSeq : (∑ i, ∑ j, |E i j * d i * d j|) = ∑ i, ∑ j, |E i j| * |d i| * |d j| := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [abs_mul]
    have hterm2 : ∀ i j : Fin n,
        |E i j| * b i * b j * (|d i| / b i - |d j| / b j)^2
          = |E i j| * b j / b i * (d i)^2 - 2 * (|E i j| * |d i| * |d j|)
            + |E i j| * b i / b j * (d j)^2 := by
      intro i j
      have hbi : b i ≠ 0 := ne_of_gt (hb i)
      have hbj : b j ≠ 0 := ne_of_gt (hb j)
      field_simp
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    rw [hSeq]
    have hsplit : (∑ i, ∑ j, (|E i j| * b j / b i * (d i)^2 - 2 * (|E i j| * |d i| * |d j|)
            + |E i j| * b i / b j * (d j)^2))
        = (∑ i, ∑ j, |E i j| * b j / b i * (d i)^2) + (∑ i, ∑ j, |E i j| * b i / b j * (d j)^2)
            - 2 * (∑ i, ∑ j, |E i j| * |d i| * |d j|) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    calc 2 * (U - ∑ i, ∑ j, |E i j| * |d i| * |d j|)
        = (∑ i, ∑ j, |E i j| * b j / b i * (d i)^2) + (∑ i, ∑ j, |E i j| * b i / b j * (d j)^2)
            - 2 * (∑ i, ∑ j, |E i j| * |d i| * |d j|) := by
            rw [hA, hB]
            ring
      _ = ∑ i, ∑ j, (|E i j| * b j / b i * (d i)^2 - 2 * (|E i j| * |d i| * |d j|)
            + |E i j| * b i / b j * (d j)^2) := by
            rw [hsplit]
      _ = ∑ i, ∑ j, |E i j| * b i * b j * (|d i| / b i - |d j| / b j)^2 := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [hterm2 i j]
