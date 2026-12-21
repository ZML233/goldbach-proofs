import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.TrailingCoefficient

theorem Conjectures.Bsd.SplitTrailingCoeffNeg : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), meromorphicTrailingCoeffAt (fun x => - f x) z = - meromorphicTrailingCoeffAt f z) := by
  exact fun f z => meromorphicTrailingCoeffAt_neg
