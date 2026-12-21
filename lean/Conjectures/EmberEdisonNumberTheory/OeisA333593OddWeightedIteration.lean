import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA333593OddWeightedIteration.A333593OddIteration

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://oeis.org/A333593
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA333593OddWeightedIteration : (∀ (p len : ℕ), Odd p → ∀ (w : ℕ → ℕ → ℤ),
    (∀ (r : ℕ) (k : Fin (len * p ^ r)) (b : Fin p),
      (w (r + 1) (p * k.val + b.val) : ZMod (p ^ (r + 1))) = (w r k.val : ZMod _)) →
    ∀ (r : ℕ) (φ : Polynomial ℤ),
      φ.comp (-1 - Polynomial.X) = -φ →
      (p ^ r : ℤ) ∣ (Finset.univ : Finset (Fin (len * p ^ r))).sum
        (fun k => (-1 : ℤ) ^ k.val * w r k.val * φ.eval (k.val : ℤ))) := by
  intro p len hp w hw r φ hφ
  simpa only [Nat.cast_pow, Oeis.A333593.oddWeightedSum] using
    Oeis.A333593.pow_dvd_oddWeightedSum hp w hw r hφ
