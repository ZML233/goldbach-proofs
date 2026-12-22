import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanTrialPowerSeries.OAI_NumberTheory_Catalan_Energy_BarrierTrialPowerHasSum

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierTrialPowerHasSum.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanTrialPowerSeries : (∀ (cs : List ℤ) (tail : List (ℂ × ℂ)) (x : ℝ),
          (∀ zr ∈ tail, ‖zr.1‖ < 1) → |x| ≤ 1 →
          HasSum (fun k : ℕ =>
              ((cs.getD k 0 : ℝ) / 100000000 +
                (tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 ^ (k + 1))).sum.re) * (x ^ k))
            ((Finset.range cs.length).sum
              (fun k => ((cs.getD k 0 : ℝ) / 100000000) * (x ^ k)) +
              (tail.map (fun zr : ℂ × ℂ => zr.2 * zr.1 / (1 - (x : ℂ) * zr.1))).sum.re)) := by
  intro cs tail x htail hx
  simpa [OAI.InternalCatalan.barrierTrial, OAI.InternalCatalan.barrierFiniteCoeff,
    OAI.InternalCatalan.barrierFinitePowerDerivative, OAI.InternalCatalan.barrierTailLinearDen,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow, map_div₀, map_intCast, map_ofNat] using
    OAI.InternalCatalan.barrierTrial_power_hasSum cs tail htail hx
