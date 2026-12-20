import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeGain.ProbeGain

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeGain : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ), 0 < T →
  ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
    (∀ (b : g.Row T) (c : g.Deep T), |(g.full T g.z₀ false b c : ℝ)| ≤ Real.exp e) ∧
    (∀ (b : g.Row T) (c : g.Deep T), d ∣ g.full T g.z₀ true b c) ∧
    e + g.scale.zeta * T * g.height ≤ Real.log |(d : ℝ)|) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.probe_target_gain
