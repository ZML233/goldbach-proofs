import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.GCongr
open Finset
set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.FerrNextPacketGapSchur : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ (η : DirichletCharacter ℂ N) (S : Finset ℕ) (γ : ℕ → ℝ) (a : ℕ → ℂ),
    let D := fun j k => star (a j) * a k * C η j k
    let E := fun (j k : ℕ) (t : ℝ) => Complex.exp ((((γ k - γ j) * t : ℝ) : ℂ) * Complex.I)
    ∀ (δ B : ℝ), 0 ≤ δ → 0 ≤ B →
    let W := fun j k => if δ < |γ k - γ j| then ‖C η j k‖ else (0:ℝ)
    (∀ j ∈ S, (∑ k ∈ S, W j k) ≤ B) → (∀ k ∈ S, (∑ j ∈ S, W j k) ≤ B) →
    ∀ t : ℝ, ‖∑ j ∈ S, ∑ k ∈ S, if δ < |γ k - γ j| then D j k * E j k t else 0‖ ≤ B * ∑ j ∈ S, ‖a j‖^2) := by
  classical
  intro N _ _ _ b C η S γ a D E δ B _ _ W row col t
  have h1 : (∑ j ∈ S, ∑ k ∈ S, W j k * ‖a j‖^2) ≤ B * ∑ j ∈ S, ‖a j‖^2 := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => by rw [← sum_mul];exact mul_le_mul_of_nonneg_right (row j hj) (sq_nonneg _)
  have h2 : (∑ j ∈ S, ∑ k ∈ S, W j k * ‖a k‖^2) ≤ B * ∑ k ∈ S, ‖a k‖^2 := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun k hk => by rw [← sum_mul];exact mul_le_mul_of_nonneg_right (col k hk) (sq_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, (W j k * ‖a j‖^2 + W j k * ‖a k‖^2) / 2 := by
      refine sum_le_sum fun j _ => (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      dsimp only [W]
      split
      · simp only [D,E,norm_mul,norm_star, Complex.norm_exp_ofReal_mul_I,mul_one]
        nlinarith [mul_nonneg (norm_nonneg (C η j k)) (sq_nonneg (‖a j‖ - ‖a k‖))]
      · simp
    _ ≤ _ := by
      simp_rw [← sum_div,sum_add_distrib]
      linarith
