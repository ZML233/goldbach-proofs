import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeAmplifiedAgreement.AmplifiedAgreement

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/AmplifiedAgreement.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeAmplifiedAgreement : (∀ {R σ : Type} [CommRing R] {p s : ℕ} [Fact p.Prime]
    (T : ℕ) (cut r : ℝ) (z : σ → OAI.NumberTheory.ABC.Witt.W p s R) (f g : OAI.NumberTheory.ABC.Witt.WP σ s R),
    0 ≤ cut → 0 ≤ r → OAI.NumberTheory.ABC.Witt.Jet z r f g →
    OAI.NumberTheory.ABC.Witt.Jet z (cut * r)
      (Finset.sum (Finset.range (T + 1)) (fun m =>
        if (m : ℝ) ≤ cut then (g - f) ^ m * f ^ (T - m) * T.choose m else 0))
      (g ^ T)) := by
  intro R σ _ p s _ T cut r z f g hc hr h
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.jet_patchPower T hc hr h
