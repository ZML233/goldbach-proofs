import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.NumberTheory.LSeries.Linearity

open scoped ENat

theorem Conjectures.Bsd.SplitDirichletDerivEq : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 < s.re → deriv (DirichletCharacter.LFunction χ) s = deriv (LSeries (fun n => χ n)) s) := by
  intro N _ χ s hs
  exact DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs
