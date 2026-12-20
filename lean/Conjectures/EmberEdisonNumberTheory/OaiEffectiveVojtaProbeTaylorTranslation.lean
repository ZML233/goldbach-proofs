import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeTaylorTranslation.TaylorTranslation

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorTranslation.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeTaylorTranslation : (∀ {σ : Type*} [Finite σ] {D J b : ℕ} {ℓ : ℤ},
      D + b ≤ J → 0 < ℓ → ∀ {a : σ → ℤ}, (∀ i, ℓ ∣ a i) →
      ∃ M : Matrix (OAI.NumberTheory.Transcendence.PolyAction.Mon σ J) (OAI.NumberTheory.Transcendence.PolyAction.Mon σ D) ℤ,
        (∀ j k, |M j k| ≤ ℓ ^ b) ∧
        ∀ (p : MvPolynomial σ ℤ) k,
          (Finset.univ.sum (fun j ↦ MvPolynomial.coeff j.val p * M j k)) % (ℓ ^ b) =
            MvPolynomial.coeff k.val (MvPolynomial.translate a p) % (ℓ ^ b)) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.shift_matrix
