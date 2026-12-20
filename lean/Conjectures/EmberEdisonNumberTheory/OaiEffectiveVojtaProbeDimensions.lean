import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeDimensions.ProbeDimensions

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeDimensions.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeDimensions : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), ∃ growth : ℕ, Filter.Eventually (fun T : ℕ =>
  Fintype.card (g.Row T) ≤ T ^ growth ∧ Fintype.card (g.Col T) ≤ T ^ growth ∧
  Real.log (Fintype.card (g.Row T) : ℝ) ≤ (g.scale.n : ℝ) + Real.log (Fintype.card (g.Col T) : ℝ)) Filter.atTop) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.dimensions
