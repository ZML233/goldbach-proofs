import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.NumberTheory.LSeries.Linearity

open scoped ENat

theorem Conjectures.Bsd.SplitAnalyticOrderFactorIff : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ f z → ∀ (n : ℕ), ((n : ℕ∞) ≤ analyticOrderAt f z ↔ ∃ g : (ℂ → ℂ), AnalyticAt ℂ g z ∧ ∀ᶠ x in nhds z, f x = (x - z) ^ n * g x)) := by
  intro f z hf n
  simpa only [smul_eq_mul] using (natCast_le_analyticOrderAt (n := n) hf)
