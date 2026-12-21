import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LSeries.Basic
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitLseriesSummableBound : (by classical exact ∀ (f : ℕ → ℂ) (s : ℂ), LSeriesSummable f s → ∃ C : ℝ, ∀ n, n ≠ 0 → ‖f n‖ ≤ C * (n : ℝ) ^ s.re) := by
  exact fun f s h => h.le_const_mul_rpow
