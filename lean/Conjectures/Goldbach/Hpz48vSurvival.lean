import Mathlib
import ResearchSupport.Defs

theorem Conjectures.Goldbach.Hpz48vSurvival : by
  classical
  exact
    ∀ (T : Finset ℕ) (P N : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℕ) (s : ℕ → ℝ),
      (∀ i ∈ T, ∀ j ∈ T, 0 ≤ f i j) →
      (∀ i ∈ T, ∑ j ∈ T, f i j ≤ P i) →
      (∀ j ∈ T, ∑ i ∈ T, f i j ≤ N j) →
      (∀ i ∈ T, |s (g i)| ≤ 1) →
      (∑ i ∈ T, (P i - N i) * s (g i)) +
        2 * (∑ i ∈ T, ∑ j ∈ T, if g i = g j then f i j else 0) ≤
        ∑ i ∈ T, (P i + N i) := by
  classical
  intro T P N f g s hf hP hN hs
  let a : ℕ → ℝ := fun i => 1-s (g i)
  let b : ℕ → ℝ := fun i => 1+s (g i)
  have ha (i : ℕ) (hi : i ∈ T) : 0 ≤ a i := by
    dsimp [a]
    linarith [(abs_le.mp (hs i hi)).2]
  have hb (i : ℕ) (hi : i ∈ T) : 0 ≤ b i := by
    dsimp [b]
    linarith [(abs_le.mp (hs i hi)).1]
  have hlocal (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) :
      2 * (if g i = g j then f i j else 0) ≤
        f i j * a i + f i j * b j := by
    by_cases h : g i = g j
    · rw [if_pos h]
      dsimp [a,b]
      rw [h]
      ring_nf
      linarith
    · rw [if_neg h, mul_zero]
      exact add_nonneg (mul_nonneg (hf i hi j hj) (ha i hi))
        (mul_nonneg (hf i hi j hj) (hb j hj))
  have hrow : (∑ i ∈ T, ∑ j ∈ T, f i j * a i) ≤
      ∑ i ∈ T, P i * a i := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hP i hi) (ha i hi)
  have hcol : (∑ i ∈ T, ∑ j ∈ T, f i j * b j) ≤
      ∑ j ∈ T, N j * b j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hN j hj) (hb j hj)
  have hbound : 2 * (∑ i ∈ T, ∑ j ∈ T, if g i = g j then f i j else 0) ≤
      ∑ i ∈ T, (P i * a i + N i * b i) := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ T, 2 * (if g i = g j then f i j else 0) := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ i ∈ T, ∑ j ∈ T, (f i j * a i + f i j * b j) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hlocal i hi j hj
      _ ≤ ∑ i ∈ T, (P i * a i + N i * b i) := by
        simp only [Finset.sum_add_distrib]
        exact add_le_add hrow hcol
  have heq : (∑ i ∈ T, (P i - N i)*s (g i)) +
      (∑ i ∈ T, (P i * a i + N i * b i)) = ∑ i ∈ T, (P i+N i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [a,b]
    ring
  linarith
