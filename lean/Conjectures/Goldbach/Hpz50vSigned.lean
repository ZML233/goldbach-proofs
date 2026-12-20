import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz50vSigned : (by
  classical
  exact
    ∀ (M G P : Finset ℕ) (b : ℕ → ℕ → ℕ → ℝ) (x : ℕ → ℕ → ℝ) (R : ℝ),
      let C := fun m i j => ∑ g ∈ G, b m g i * b m g j
      (∀ m ∈ M, ∀ i ∈ P, 0 ≤ x m i) →
      (∀ m ∈ M, ∀ y : ℕ → ℝ, (∀ i ∈ P, 0 ≤ y i) →
        (∑ i ∈ P, ∑ j ∈ P, max (C m i j) 0 * y i * y j) ≤ R * ∑ i ∈ P, y i ^ 2) →
      (∑ m ∈ M, ∑ g ∈ G, (∑ i ∈ P, b m g i * x m i)^2) +
        (∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, max (-C m i j) 0 * x m i * x m j) ≤
        R * ∑ m ∈ M, ∑ i ∈ P, (x m i)^2) := by
  classical
  intro M G P b x R
  dsimp only
  intro hnonneg hquad
  let C : ℕ → ℕ → ℕ → ℝ := fun m i j => ∑ g ∈ G, b m g i * b m g j
  have hFirst : ∀ m ∈ M,
      ∑ g ∈ G, (∑ i ∈ P, b m g i * x m i)^2 =
        ∑ i ∈ P, ∑ j ∈ P, C m i j * x m i * x m j := by
    intro m hm
    calc
      ∑ g ∈ G, (∑ i ∈ P, b m g i * x m i)^2
          = ∑ g ∈ G, ∑ i ∈ P, ∑ j ∈ P,
              (b m g i * x m i) * (b m g j * x m j) := by
            apply Finset.sum_congr rfl
            intro g hg
            rw [sq, Finset.sum_mul_sum]
      _ = ∑ i ∈ P, ∑ g ∈ G, ∑ j ∈ P,
              (b m g i * x m i) * (b m g j * x m j) := by
            rw [Finset.sum_comm]
      _ = ∑ i ∈ P, ∑ j ∈ P, ∑ g ∈ G,
              (b m g i * x m i) * (b m g j * x m j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_comm]
      _ = ∑ i ∈ P, ∑ j ∈ P, C m i j * x m i * x m j := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            dsimp only [C]
            calc
              ∑ g ∈ G, (b m g i * x m i) * (b m g j * x m j)
                  = ∑ g ∈ G,
                      (b m g i * b m g j) * x m i * x m j := by
                    apply Finset.sum_congr rfl
                    intro g hg
                    ring
              _ = (∑ g ∈ G, b m g i * b m g j) * x m i * x m j := by
                    rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hmax : ∀ (m i j : ℕ),
      C m i j * x m i * x m j +
          max (-C m i j) 0 * x m i * x m j =
        max (C m i j) 0 * x m i * x m j := by
    intro m i j
    by_cases hc : 0 ≤ C m i j
    · have hneg : -C m i j ≤ 0 := by linarith
      rw [max_eq_left hc, max_eq_right hneg]
      ring
    · have hc' : C m i j ≤ 0 := by linarith
      have hneg : 0 ≤ -C m i j := by linarith
      rw [max_eq_right hc', max_eq_left hneg]
      ring
  have hCombine : ∀ m ∈ M,
      (∑ i ∈ P, ∑ j ∈ P, C m i j * x m i * x m j) +
        (∑ i ∈ P, ∑ j ∈ P, max (-C m i j) 0 * x m i * x m j) =
      ∑ i ∈ P, ∑ j ∈ P, max (C m i j) 0 * x m i * x m j := by
    intro m hm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hmax m i j
  have hLHS :
      (∑ m ∈ M, ∑ g ∈ G, (∑ i ∈ P, b m g i * x m i)^2) +
        (∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, max (-C m i j) 0 * x m i * x m j) =
      ∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, max (C m i j) 0 * x m i * x m j := by
    have h₁ : (∑ m ∈ M, ∑ g ∈ G, (∑ i ∈ P, b m g i * x m i)^2) =
        ∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, C m i j * x m i * x m j := by
      apply Finset.sum_congr rfl
      intro m hm
      exact hFirst m hm
    rw [h₁, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    exact hCombine m hm
  have hBound : ∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, max (C m i j) 0 * x m i * x m j ≤
      R * ∑ m ∈ M, ∑ i ∈ P, (x m i)^2 := by
    calc
      ∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, max (C m i j) 0 * x m i * x m j
          ≤ ∑ m ∈ M, R * ∑ i ∈ P, (x m i)^2 := by
            apply Finset.sum_le_sum
            intro m hm
            exact hquad m hm (fun i => x m i) (hnonneg m hm)
      _ = R * ∑ m ∈ M, ∑ i ∈ P, (x m i)^2 := by
            rw [Finset.mul_sum]
  calc
    (∑ m ∈ M, ∑ g ∈ G, (∑ i ∈ P, b m g i * x m i)^2) +
        (∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, max (-C m i j) 0 * x m i * x m j)
        = ∑ m ∈ M, ∑ i ∈ P, ∑ j ∈ P, max (C m i j) 0 * x m i * x m j := hLHS
    _ ≤ R * ∑ m ∈ M, ∑ i ∈ P, (x m i)^2 := hBound
