import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaObstructionProbeParameters.ProbeParameters
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaNetworkStageCongruence.TransportNetwork

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportNetwork.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaNetworkStageCongruence : (∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : ℕ) (i : Fin P.σ.N)
      {D : Type} [Fintype D] [DecidableEq D] (A B M : Matrix D D ℤ),
      OAI.NumberTheory.ABC.Transport.red (P.prime i ^ P.prec T) A = OAI.NumberTheory.ABC.Transport.red (P.prime i ^ P.prec T) B →
      M.det ≠ 0 → B.det ≠ 0 →
      OAI.NumberTheory.ABC.Transport.red (P.prime i ^ P.prec T) (A * M) =
        OAI.NumberTheory.ABC.Transport.red (P.prime i ^ P.prec T) (B * M) ∧ (B * M).det ≠ 0) := by
  intro P T i D _ _ A B M hab hM hB
  constructor
  · rw [OAI.NumberTheory.ABC.Transport.red_mul, OAI.NumberTheory.ABC.Transport.red_mul, hab]
  · rw [Matrix.det_mul]
    exact mul_ne_zero hB hM
