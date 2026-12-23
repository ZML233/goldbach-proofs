import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace QuarterFifth.Blind19
open Finset
noncomputable section

def moved (w u v : ℕ → ℝ) (i : ℕ) := w i - u i + v i

theorem response (I : Finset ℕ) (w u v F : ℕ → ℝ) :
    (∑ i ∈ I, moved w u v i * F i) =
    (∑ i ∈ I, w i * F i) - (∑ i ∈ I, u i * F i) + ∑ i ∈ I, v i * F i := by
  simp only [moved, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]

theorem invisible (I : Finset ℕ) (w u v F : ℕ → ℝ) (c : ℝ)
    (mass : ∑ i ∈ I, u i = ∑ i ∈ I, v i)
    (flat : ∀ i ∈ I, u i ≠ 0 ∨ v i ≠ 0 → F i = c) :
    (∑ i ∈ I, moved w u v i * F i) = ∑ i ∈ I, w i * F i := by
  have aux : (∑ i ∈ I, u i * F i) = (∑ i ∈ I, v i * F i) := by
    calc
      _ = (∑ i ∈ I, u i) * c := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        by_cases h : u i = 0
        · simp [h]
        · rw [flat i hi (.inl h)]
      _ = _ := by
        rw [mass, sum_mul]
        apply sum_congr rfl
        intro i hi
        by_cases h : v i = 0
        · simp [h]
        · rw [flat i hi (.inr h)]
  rw [response, aux, sub_add_cancel]

theorem primeLoss (I : Finset ℕ) (w u v F : ℕ → ℝ)
    (empty : ∀ i ∈ I, v i * F i = 0) :
    (∑ i ∈ I, moved w u v i * F i) =
    (∑ i ∈ I, w i * F i) - ∑ i ∈ I, u i * F i := by
  rw [response, sum_eq_zero empty, add_zero]

theorem capacity (I : Finset ℕ) (r b : ℕ → ℝ) (c : ℝ)
    (h : c * (∑ i ∈ I, b i) < ∑ i ∈ I, r i) :
    ∃ i ∈ I, c * b i < r i := by
  rw [mul_sum] at h
  by_contra! hn
  exact (not_le_of_gt h) (sum_le_sum hn)

theorem failure {G P : ℝ} (hg : 0.0449 ≤ G) (hp : 0 ≤ P) :
    0.00736699 < G + P := by linarith

#print axioms response
#print axioms invisible
#print axioms primeLoss
#print axioms capacity
#print axioms failure
end
end QuarterFifth.Blind19
