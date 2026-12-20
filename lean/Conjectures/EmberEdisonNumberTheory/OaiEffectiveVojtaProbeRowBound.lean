import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeRowBound.ProbeRowBound

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeRowBound : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ), 0 < T →
  ∀ (z : g.σ → ℤ) (r : ℝ), 0 ≤ r →
  (∀ i, |(z i : ℝ)| + 1 ≤ Real.exp r) →
  ∀ (a : Bool) (A : ℝ), ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K →
    ∀ b : g.Row T, Finset.sum Finset.univ (fun c : g.Deep T => ‖g.full T z a b c‖) ≤
      Real.exp (T * g.R + ((A + g.rate a + g.margin / 2) * g.K * T) * r)) := by
  intro g T hT z r hr hz a A hA b
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.probe_row_l1_bound g T hT hr hz a hA b
