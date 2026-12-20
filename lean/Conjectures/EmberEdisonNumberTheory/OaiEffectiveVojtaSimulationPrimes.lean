import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationPrimes.SimulationPrimes

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SimulationPrimes.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationPrimes : (∀ (n : ℕ) (e : ℤ) (A L : ℝ), 10 ≤ L → e ≠ 0 →
      |(e : ℝ)| ≤ Real.exp A → (n : ℝ) + 2 * A ≤ Real.exp L →
      ∃ f : Fin n → ℕ, Function.Injective f ∧
        ∀ i, (f i).Prime ∧ (¬ (f i : ℤ) ∣ e) ∧
          L ≤ Real.log (f i) ∧ Real.log (f i) ≤ 6 * L) := by
  intro n e A L hL he hsize hbudget
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.helper_primes hL he hsize hbudget
