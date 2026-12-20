import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz50vRemainder : (by
  classical
  exact
    ∀ (P : Finset ℕ) (K : ℕ → ℕ → ℝ) (w x : ℕ → ℝ) (R : ℝ),
      (∀ i ∈ P, ∀ j ∈ P, 0 ≤ K i j ∧ K i j = K j i) →
      (∀ i ∈ P, 0 < w i ∧ (∑ j ∈ P, K i j * w j) ≤ R * w i) →
      (∑ i ∈ P, ∑ j ∈ P, K i j * x i * x j) +
        (∑ i ∈ P, ∑ j ∈ P, K i j * w i * w j * (x i / w i - x j / w j)^2) / 2 ≤
        R * ∑ i ∈ P, x i ^ 2) := by
  classical
  intro P K w x R hsym hdiag
  have hwne : ∀ i ∈ P, w i ≠ 0 := by
    intro i hi
    exact ne_of_gt (hdiag i hi).1
  let Q : ℝ := ∑ i ∈ P, ∑ j ∈ P, K i j * x i * x j
  let T : ℝ := ∑ i ∈ P, ∑ j ∈ P,
    K i j * w i * w j * (x i / w i - x j / w j)^2
  let B : ℝ := ∑ i ∈ P, ∑ j ∈ P, K i j * (w j / w i) * x i ^ 2
  let C : ℝ := ∑ i ∈ P, ∑ j ∈ P, K i j * (w i / w j) * x j ^ 2
  let A : ℝ := ∑ i ∈ P, ((∑ j ∈ P, K i j * w j) / w i) * x i ^ 2
  have hpt : ∀ i ∈ P, ∀ j ∈ P,
      K i j * w i * w j * (x i / w i - x j / w j)^2 =
        K i j * (w j / w i) * x i ^ 2 +
          K i j * (w i / w j) * x j ^ 2 -
            2 * (K i j * x i * x j) := by
    intro i hi j hj
    have hwi := hwne i hi
    have hwj := hwne j hj
    field_simp
    ring
  have hExpand : T = B + C - 2 * Q := by
    dsimp only [T, B, C, Q]
    calc
      (∑ i ∈ P, ∑ j ∈ P,
          K i j * w i * w j * (x i / w i - x j / w j)^2)
          = ∑ i ∈ P, ∑ j ∈ P,
              (K i j * (w j / w i) * x i ^ 2 +
                K i j * (w i / w j) * x j ^ 2 -
                  2 * (K i j * x i * x j)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact hpt i hi j hj
      _ = (∑ i ∈ P, ∑ j ∈ P, K i j * (w j / w i) * x i ^ 2) +
          (∑ i ∈ P, ∑ j ∈ P, K i j * (w i / w j) * x j ^ 2) -
            2 * (∑ i ∈ P, ∑ j ∈ P, K i j * x i * x j) := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hCB : C = B := by
    dsimp only [C, B]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [(hsym j hj i hi).2]
  have hBA : B = A := by
    dsimp only [B, A]
    apply Finset.sum_congr rfl
    intro i hi
    have hwi := hwne i hi
    calc
      ∑ j ∈ P, K i j * (w j / w i) * x i ^ 2
          = ∑ j ∈ P, (K i j * w j / w i) * x i ^ 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            field_simp
      _ = (∑ j ∈ P, K i j * w j / w i) * x i ^ 2 := by
            rw [Finset.sum_mul]
      _ = ((∑ j ∈ P, K i j * w j) / w i) * x i ^ 2 := by
            rw [Finset.sum_div]
  have hIdentity : Q + T / 2 = A := by
    rw [hExpand, hCB, hBA]
    dsimp only [Q]
    ring
  have hBound : A ≤ R * ∑ i ∈ P, x i ^ 2 := by
    dsimp only [A]
    calc
      ∑ i ∈ P, ((∑ j ∈ P, K i j * w j) / w i) * x i ^ 2
          ≤ ∑ i ∈ P, R * x i ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            have hwi : 0 < w i := (hdiag i hi).1
            have hle : (∑ j ∈ P, K i j * w j) ≤ R * w i := (hdiag i hi).2
            have hdiv : (∑ j ∈ P, K i j * w j) / w i ≤ R := by
              rw [div_le_iff₀ hwi]
              exact hle
            exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg (x i))
      _ = R * ∑ i ∈ P, x i ^ 2 := by rw [Finset.mul_sum]
  calc
    (∑ i ∈ P, ∑ j ∈ P, K i j * x i * x j) +
      (∑ i ∈ P, ∑ j ∈ P, K i j * w i * w j * (x i / w i - x j / w j)^2) / 2
        = Q + T / 2 := rfl
    _ = A := hIdentity
    _ ≤ R * ∑ i ∈ P, x i ^ 2 := hBound
