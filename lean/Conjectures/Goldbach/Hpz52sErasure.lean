import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpz52sErasure : (by
  classical
  exact
    ∀ (n : ℕ) (p q : Fin n → ℝ), 2 ≤ n →
      (∀ i, 0 ≤ q i ∧ q i ≤ p i) →
      let M := ∑ i, p i
      let R := ∑ i, q i
      ∀ j, M - n * (M - R) - Real.sqrt (((n:ℝ)-1) * ∑ i, ((n:ℝ) * p i - M)^2)
        ≤ (n:ℝ) * q j) := by
  classical
  intro n p q hn hpq
  dsimp only
  let M : ℝ := ∑ i : Fin n, p i
  let R : ℝ := ∑ i : Fin n, q i
  intro j
  change M - (n : ℝ) * (M - R) -
      Real.sqrt (((n : ℝ) - 1) * ∑ i : Fin n, ((n : ℝ) * p i - M)^2) ≤
    (n : ℝ) * q j
  let x : Fin n → ℝ := fun i => (n : ℝ) * p i - M
  have hn1 : (1 : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hadd : ∑ i : Fin n, (n : ℝ) * p i = (n : ℝ) * M := by
    dsimp only [M]
    exact (Finset.mul_sum Finset.univ p (n : ℝ)).symm
  have hMsum : ∑ i : Fin n, M = (n : ℝ) * M := by
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]
  have hxsum : ∑ i : Fin n, x i = 0 := by
    dsimp only [x]
    rw [Finset.sum_sub_distrib, hadd, hMsum]
    ring
  have hcard_erase : (Finset.univ.erase j).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp [Fintype.card_fin]
  have hcard_cast : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) - 1 := by
    rw [hcard_erase]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have hsum_erase : ∑ i ∈ Finset.univ.erase j, x i = -x j := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := x)
      (a := j) (Finset.mem_univ j)
    rw [hxsum] at h
    linarith
  have herasesq : ∑ i ∈ Finset.univ.erase j, (x i)^2 ≤
      ∑ i : Fin n, (x i)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    intro i hi hnot
    positivity
  have hcauchy := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ.erase j) (f := x)
  rw [hsum_erase, hcard_cast] at hcauchy
  have hnm1 : 0 ≤ (n : ℝ) - 1 := by linarith
  have herasesq' : ((n : ℝ) - 1) * ∑ i ∈ Finset.univ.erase j, (x i)^2 ≤
      ((n : ℝ) - 1) * ∑ i : Fin n, (x i)^2 :=
    mul_le_mul_of_nonneg_left herasesq hnm1
  have hxjsq : (x j)^2 ≤
      ((n : ℝ) - 1) * ∑ i : Fin n, (x i)^2 := by
    have h1 : (-x j)^2 ≤
        ((n : ℝ) - 1) * ∑ i ∈ Finset.univ.erase j, (x i)^2 := by
      simpa [sq] using hcauchy
    have h2 : (-x j)^2 = (x j)^2 := by ring
    rw [h2] at h1
    exact le_trans h1 herasesq'
  let K : ℝ := ((n : ℝ) - 1) * ∑ i : Fin n, (x i)^2
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg hnm1 (Finset.sum_nonneg (fun i hi => sq_nonneg (x i)))
  have hsqrt_ge : -Real.sqrt K ≤ x j := by
    have habs : |x j| ≤ Real.sqrt K := Real.abs_le_sqrt hxjsq
    have := neg_abs_le (x j)
    linarith
  change -Real.sqrt K ≤ (n : ℝ) * p j - M at hsqrt_ge
  have hloss : M - R = ∑ i : Fin n, (p i - q i) := by
    dsimp only [M, R]
    rw [Finset.sum_sub_distrib]
  have hq_le : p j - q j ≤ M - R := by
    rw [hloss]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin n => p i - q i)
      (fun i hi => sub_nonneg.mpr (hpq i).2) (Finset.mem_univ j)
  have hq_lower : p j - (M - R) ≤ q j := by linarith
  have hqmul : (n : ℝ) * (p j - (M - R)) ≤ (n : ℝ) * q j :=
    mul_le_mul_of_nonneg_left hq_lower hn0
  have hpn : (n : ℝ) * p j - (n : ℝ) * (M - R) ≤ (n : ℝ) * q j := by
    have hEq : (n : ℝ) * (p j - (M - R)) =
        (n : ℝ) * p j - (n : ℝ) * (M - R) := by ring
    rwa [hEq] at hqmul
  have hupper : M - (n : ℝ) * (M - R) - Real.sqrt K ≤
      (n : ℝ) * p j - (n : ℝ) * (M - R) := by linarith
  exact le_trans hupper hpn
