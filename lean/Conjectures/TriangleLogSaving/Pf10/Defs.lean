import Mathlib

namespace Pf10
noncomputable section

open scoped BigOperators Classical
open Finset

def kappa : ℝ := Real.log (4 / 3) / Real.log 2

lemma kappa_pos : 0 < kappa := by
  unfold kappa
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

def eAdd (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

def isD (Y x : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ Y < p₁ ^ 3 ∧ p₁ < p₂ ∧ x = p₁ * p₂

def isT (Y x : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ Y < p₁ ^ 3 ∧ p₁ ^ 5 ≤ Y ^ 2 ∧ p₁ < p₂ ∧ x = p₁ * p₂

def fSub (Y x : ℕ) : ℝ :=
  (if isD Y x then (1 : ℝ) else 0) - (if isT Y x then (1 : ℝ) else 0) / kappa

def fExp (Y c d : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Ioc c d, (fSub Y x : ℂ) * eAdd (α * x)

def pExp (a b : ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ Ioc a b, (if q.Prime then (1 : ℂ) else 0) * eAdd (α * q)

lemma abs_fSub_le (Y x : ℕ) : |fSub Y x| ≤ 1 + 1 / kappa := by
  unfold fSub
  have hk := kappa_pos
  have h1k : 0 < 1 / kappa := div_pos one_pos hk
  by_cases hD : isD Y x <;> by_cases hT : isT Y x <;> simp only [hD, hT, ite_true, ite_false]
  · rw [abs_le]; constructor <;> linarith
  · simp only [zero_div, sub_zero, abs_one]; linarith
  · simp only [zero_sub, abs_neg, abs_of_pos h1k]; linarith
  · simp only [zero_div, sub_zero, abs_zero]; linarith

end
end Pf10
