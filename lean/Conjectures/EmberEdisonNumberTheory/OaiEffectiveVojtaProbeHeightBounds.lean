import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeScales.ProbeScales
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds.ProbeHeightBounds

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeScales.lean#L73-L132
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHeightBounds : (∀ g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement,
      Real.exp g.K ≤ (g.scale.n : ℝ) ∧
      Real.exp (10 ^ 5 * g.size) ≤ g.height ∧
      Real.exp (Real.exp (g.scale.n : ℝ)) ≤ g.height) := by
  intro g
  exact ⟨g.n_lo, g.height_big, g.H_lo⟩
