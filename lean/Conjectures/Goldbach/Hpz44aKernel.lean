import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz44aKernel : (by
  classical
  exact
    ∀ (I H : Finset ℕ) (p B : ℕ → ℚ) (e : ℕ → ℕ → ℚ),
      (∀ h ∈ H, 0 ≤ p h) → (∑ h ∈ H, p h) = 1 →
      (∀ h ∈ H, (∑ i ∈ I, (e h i)^2) ≤ B h) →
      2 * (∑ i ∈ I, (∑ h ∈ H, p h * e h i)^2) +
        (∑ h ∈ H, ∑ k ∈ H, p h * p k * ∑ i ∈ I, (e h i - e k i)^2) ≤
        2 * ∑ h ∈ H, p h * B h) := by
  classical
  intro I H p B e hp hn he
  have eq (i : ℕ) :
      (∑ h ∈ H, ∑ k ∈ H, p h * p k * (e h i - e k i)^2) =
      2 * (∑ h ∈ H, p h * (e h i)^2) - 2 * (∑ h ∈ H, p h * e h i)^2 := by
    have aux (h k : ℕ) : p h * p k * (e h i - e k i)^2 =
        (p h * (e h i)^2) * p k + p h * (p k * (e k i)^2) -
        2 * (p h * e h i) * (p k * e k i) := by ring
    simp only [aux, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hn, one_mul, mul_one]
    ring
  have hsum :
      (∑ h ∈ H, ∑ k ∈ H, p h * p k * ∑ i ∈ I, (e h i - e k i)^2) =
      ∑ i ∈ I, ∑ h ∈ H, ∑ k ∈ H, p h * p k * (e h i - e k i)^2 := by
    rw [sum_comm (s := I)]
    apply sum_congr rfl
    intro h _
    rw [sum_comm (s := I)]
    simp only [mul_sum]
  have hb := sum_le_sum (s := H) (fun h hh =>
    mul_le_mul_of_nonneg_left (he h hh) (hp h hh))
  simp only [mul_sum] at hb
  rw [sum_comm] at hb
  rw [hsum]
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  linarith
