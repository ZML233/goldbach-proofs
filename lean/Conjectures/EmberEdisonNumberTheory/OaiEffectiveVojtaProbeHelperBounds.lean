import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHelperBounds.ProbeHelperBounds

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHelperBounds : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : ℕ), 0 < T →
  (∀ (a : Bool) (b : g.Row T) (c : g.Deep T),
    |(g.full T g.z₀ a b c : ℝ)| ≤ Real.exp (3 * T * g.height)) ∧
  ∀ (z : g.σ → ℤ), (∀ i, |(z i : ℝ)| ≤ Real.exp (Real.exp (-390 * g.size) * g.height)) →
    ∀ (a : Bool) (b : g.Row T), Finset.sum Finset.univ (fun c : g.Deep T => ‖g.full T z a b c‖) ≤
      Real.exp (Real.exp (-300 * g.size) * T * g.height)) := by
  intro g T hT
  exact ⟨g.probe_target_small T hT, fun z hz => g.probe_helper_tiny T hT z hz⟩
