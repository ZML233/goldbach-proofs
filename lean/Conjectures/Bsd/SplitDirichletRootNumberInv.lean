import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.NumberTheory.LSeries.Linearity

open scoped ENat

theorem Conjectures.Bsd.SplitDirichletRootNumberInv : (by classical exact ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → DirichletCharacter.rootNumber χ * DirichletCharacter.rootNumber χ⁻¹ = 1) := by
  intro N _ χ hp
  exact DirichletCharacter.rootNumber_mul_rootNumber_inv hp
