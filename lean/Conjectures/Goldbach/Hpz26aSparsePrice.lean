import Mathlib

open Finset

private lemma int_quad_bound' (p d : ℤ) : p * d ≤ d ^ 2 + p ^ 2 / 4 := by
  rcases Int.even_or_odd p with ⟨t, hp⟩ | ⟨t, hp⟩
  · subst p
    have hdiv : (t + t) ^ 2 / 4 = t ^ 2 := by
      have h4 : (t + t) ^ 2 = 4 * t ^ 2 := by ring
      rw [h4, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]
    rw [hdiv]
    nlinarith [sq_nonneg (t - d)]
  · subst p
    have hsq : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
    have hdiv : (2 * t + 1) ^ 2 / 4 = t ^ 2 + t := by
      rw [hsq]
      omega
    rw [hdiv]
    nlinarith [sq_nonneg (2 * d - (2 * t + 1))]

private theorem sparse_core (E : Finset ℕ) (x : ℕ → ℤ) :
    let k := ((E.filter (fun i => x i ≠ 0)).card : ℤ)
    let cost := fun h : ℕ → ℤ => (∑ i ∈ E, (x i) ^ 2) - (∑ i ∈ E, h i * x i) +
      ∑ i ∈ E.filter (fun i => h i ≠ 0), ((h i) ^ 2 / 4 + 1)
    (∀ h, k ≤ cost h) ∧ cost (fun i => 2 * x i) = k := by
  classical
  intro k cost
  have hpoint_nonneg : ∀ (i : ℕ) (h : ℕ → ℤ),
      (if x i ≠ 0 then (1 : ℤ) else 0) ≤
        (x i) ^ 2 - h i * x i +
          (if h i ≠ 0 then (h i) ^ 2 / 4 + 1 else 0) := by
    intro i h
    by_cases hx : x i = 0
    · simp only [hx, if_false, ne_eq, not_true_eq_false, zero_pow two_ne_zero,
        zero_mul, sub_zero]
      by_cases hh : h i = 0
      · simp [hh]
      · rw [if_pos hh]
        have hnonneg : 0 ≤ (h i) ^ 2 / 4 := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
        linarith
    · rw [if_pos hx]
      by_cases hh : h i = 0
      · simp only [hh, mul_zero, sub_zero, if_false, ne_eq, not_true_eq_false]
        have hx1 : (x i) ^ 2 ≥ 1 := by
          have hpos : 0 < (x i) ^ 2 := sq_pos_of_ne_zero hx
          omega
        linarith
      · rw [if_pos hh]
        have hq := int_quad_bound' (h i) (x i)
        linarith
  constructor
  · intro h
    have hsum : k = ∑ i ∈ E, (if x i ≠ 0 then (1 : ℤ) else 0) := by
      dsimp [k]
      rw [Finset.sum_boole]
    rw [hsum]
    dsimp [cost]
    have hsum_point : (∑ i ∈ E, (if x i ≠ 0 then (1 : ℤ) else 0)) ≤
        ∑ i ∈ E, ((x i) ^ 2 - h i * x i +
          (if h i ≠ 0 then (h i) ^ 2 / 4 + 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpoint_nonneg i h
    have hsum_rhs : (∑ i ∈ E, ((x i) ^ 2 - h i * x i +
          (if h i ≠ 0 then (h i) ^ 2 / 4 + 1 else 0))) =
        (∑ i ∈ E, (x i) ^ 2) - (∑ i ∈ E, h i * x i) +
          ∑ i ∈ E.filter (fun i => h i ≠ 0), ((h i) ^ 2 / 4 + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      have hboole : (∑ i ∈ E, (if h i ≠ 0 then (h i) ^ 2 / 4 + 1 else 0)) =
          ∑ i ∈ E.filter (fun i => h i ≠ 0), ((h i) ^ 2 / 4 + 1) := by
        rw [Finset.sum_filter]
      exact hboole
    linarith
  · -- equality at h = 2*x
    dsimp [cost]
    have hterm : ∀ i ∈ E,
        (x i) ^ 2 - (2 * x i) * x i +
          (if 2 * x i ≠ 0 then (2 * x i) ^ 2 / 4 + 1 else 0) =
        (if x i ≠ 0 then (1 : ℤ) else 0) := by
      intro i hi
      by_cases hx : x i = 0
      · simp [hx]
      · have hx2 : 2 * x i ≠ 0 := by intro h; apply hx; omega
        rw [if_pos hx, if_pos hx2]
        have hsq : (2 * x i) ^ 2 = 4 * (x i) ^ 2 := by ring
        have hdiv : (2 * x i) ^ 2 / 4 = (x i) ^ 2 := by
          rw [hsq, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]
        rw [hdiv]
        ring
    have hsum : (∑ i ∈ E, ((x i) ^ 2 - (2 * x i) * x i +
          (if 2 * x i ≠ 0 then (2 * x i) ^ 2 / 4 + 1 else 0))) =
        ∑ i ∈ E, (if x i ≠ 0 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl hterm
    have hsep : (∑ i ∈ E, ((x i) ^ 2 - (2 * x i) * x i +
          (if 2 * x i ≠ 0 then (2 * x i) ^ 2 / 4 + 1 else 0))) =
        (∑ i ∈ E, (x i) ^ 2) - (∑ i ∈ E, (2 * x i) * x i) +
          ∑ i ∈ E.filter (fun i => 2 * x i ≠ 0), (((2 * x i) ^ 2 / 4 + 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_filter]
    rw [← hsep, hsum]
    dsimp [k]
    rw [Finset.sum_boole]


theorem Conjectures.Goldbach.Hpz26aSparsePrice : (by
  classical
  exact
    ∀ (E : Finset ℕ) (x : ℕ → ℤ),
      let k := ((E.filter (fun i => x i ≠ 0)).card : ℤ)
      let cost := fun h : ℕ → ℤ => (∑ i ∈ E, (x i)^2) - (∑ i ∈ E, h i*x i) +
        ∑ i ∈ E.filter (fun i => h i ≠ 0), ((h i)^2 / 4 + 1)
      (∀ h, k ≤ cost h) ∧ cost (fun i => 2*x i) = k) := by
  intro E x
  exact sparse_core E x
