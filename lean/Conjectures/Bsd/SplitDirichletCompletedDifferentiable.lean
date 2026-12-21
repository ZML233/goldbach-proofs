import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.NumberTheory.LSeries.Linearity

open scoped ENat

theorem Conjectures.Bsd.SplitDirichletCompletedDifferentiable : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → Differentiable ℂ (DirichletCharacter.completedLFunction χ)) := by
  intro N _ χ h
  exact DirichletCharacter.differentiable_completedLFunction h
