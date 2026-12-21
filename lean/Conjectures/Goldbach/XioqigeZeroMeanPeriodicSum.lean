import Mathlib
import Conjectures.Goldbach.XioqigeZeroMeanPeriodicSum.DigitSumKit
import Conjectures.Goldbach.XioqigeZeroMeanPeriodicSum.DivisorFilterReindexKit
import Conjectures.Goldbach.XioqigeZeroMeanPeriodicSum.DivisorsOddCountKit
import Conjectures.Goldbach.XioqigeZeroMeanPeriodicSum.FrobeniusNumberKit
import Conjectures.Goldbach.XioqigeZeroMeanPeriodicSum.PeriodicSumBoundKit
import Conjectures.Goldbach.XioqigeZeroMeanPeriodicSum.SingularSeriesBoundsKit

theorem Conjectures.Goldbach.XioqigeZeroMeanPeriodicSum : (∀ (f : ℕ → ℝ) (q : ℕ) (D : ℝ),
  0 < q → 0 ≤ D → (∀ n : ℕ, f (q+n) = f n) →
  (∑ n ∈ Finset.range q, f n) = 0 → (∀ n : ℕ, ‖f n‖ ≤ D) →
  ∀ N : ℕ, ‖∑ n ∈ Finset.range N, f n‖ ≤ (q : ℝ) * D) := by
  intro f q D hq hD hp hz hb N
  exact GoldbachCircleToolkit.PeriodicSumBoundKit.periodic_sum_norm_le_mul hq hD hp hz hb N
