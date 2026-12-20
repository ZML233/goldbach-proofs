import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationBudget.SimulationBudget

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CongruentLabels.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationBudget : (∀ g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement,
  10 ≤ Real.exp (-400 * g.size) * g.height ∧
    (g.scale.N : ℝ) + 2 * (g.C * g.H) ≤ Real.exp (Real.exp (-400 * g.size) * g.height)) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.simulation_prime_budget
