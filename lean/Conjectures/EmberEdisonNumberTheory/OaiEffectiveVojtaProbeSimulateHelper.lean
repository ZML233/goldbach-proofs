import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeSimulateHelper.SimulateHelper

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeCongruences.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeSimulateHelper : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T q : ℕ) (z : g.σ → ℤ), 0 < T → q.Prime →
  (∀ t, (q : ℤ) ^ g.s ∣ z t - g.z₀ t) →
  Real.log (q : ℝ) ≤ Real.exp (-399 * g.size) * g.height →
  (∀ t, |(z t : ℝ)| ≤ Real.exp (Real.exp (-390 * g.size) * g.height)) →
  let b : ℕ := ⌊Real.exp (-10 * g.size) * T⌋₊
  ∃ M : Matrix (g.Deep T) (g.Col T) ℤ,
    (∀ a r c, |((g.full T z a * M) r c : ℝ)| ≤ Real.exp (Real.exp (-160 * g.size) * T * g.height)) ∧
    (∀ a r c, Int.ModEq ((q : ℤ) ^ b) ((g.full T z a * M) r c) (g.full T g.z₀ a r (g.inc T c)))) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.simulate_at_helper
