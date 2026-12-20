import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationHelperLift.HelperLift

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationHelperLift : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (q : ℕ), q.Prime → (¬ (q : ℤ) ∣ g.e) →
    Real.log (q : ℝ) ≤ Real.exp (-399 * g.size) * g.height →
    ∃ z : g.σ → ℤ, g.label z ∧
      (∀ i, (q : ℤ) ^ g.s ∣ z i - g.z₀ i) ∧
      (∀ i, |(z i : ℝ)| ≤ Real.exp (Real.exp (-390 * g.size) * g.height))) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.small_helper_lift
