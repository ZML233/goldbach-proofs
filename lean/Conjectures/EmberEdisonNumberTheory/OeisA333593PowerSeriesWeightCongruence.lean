import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA333593PowerSeriesWeightCongruence.A333593WeightCongruence

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://oeis.org/A333593
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA333593PowerSeriesWeightCongruence : (∀ (p r m : ℕ), p.Prime → p ^ r ∣ m →
    (1 - PowerSeries.X : PowerSeries (ZMod (p ^ (r + 1)))) ^ (p * m) =
      (1 - PowerSeries.X ^ p) ^ m) := by
  intro p r m hp hm
  exact Oeis.A333593.one_sub_X_pow_eq_pow_X_pow hp hm
