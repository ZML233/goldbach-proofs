import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeDivisibility.ProbeDivisibility

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerProbes.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeDivisibility : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ) (b : g.Row T) (c : g.Deep T),
  MvPolynomial.eval g.z₀ g.m₀ ^ (T - 3 * g.depth T) ∣ g.full T g.z₀ true b c) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.probe_target_divisibility
