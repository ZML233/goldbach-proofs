import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeTargetBound.ProbeTargetBound

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeTargetBound : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ), 0 < T →
  ∀ (a : Bool) (A : ℝ), ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K → A ≤ g.C →
    ∀ (b : g.Row T) (c : g.Deep T),
      |(g.full T g.z₀ a b c : ℝ)| ≤ Real.exp ((A + g.rate a + g.margin) * T * g.H)) := by
  intro g T hT a A hA hAC b c
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.probe_target_bound g T hT a hA hAC b c
