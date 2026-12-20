import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaCertifiedProbes.CertifiedProbes

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CertifiedProbes.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaCertifiedProbes : (∀ {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (n : ℝ) (T k : ℕ),
    Real.log (Fintype.card R : ℝ) ≤ n + Real.log (Fintype.card C : ℝ) →
    Real.exp n ≤ (T : ℝ) → Fintype.card C ≤ T ^ k →
    Fintype.card R ≤ T ^ (k + 1)) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.row_count_of_log_aspect
