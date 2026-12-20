import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaNetworkStageCongruence.TransportNetwork
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaNetworkStageBounds : (∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (T : ℕ)
      (W : OAI.NumberTheory.ABC.Decoder.PacketSys (OAI.NumberTheory.ABC.Decoder.G P.s ℤ))
      (z : Fin P.σ.N → Fin P.σ.n → ℤ)
      (net : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Network P T W z),
    (∀ j, (net.leg P.star j * net.via).det ≠ 0) ∧
    (∀ (i : Fin P.σ.N), i ≠ P.star → ∀ j,
      OAI.NumberTheory.ABC.Transport.red (P.prime i ^ P.prec T) (net.leg i j * net.via) =
        OAI.NumberTheory.ABC.Transport.red (P.prime i ^ P.prec T) (net.leg P.star j * net.via)) ∧
    (∀ i j (row col : net.D), |((net.leg i j * net.via) row col : ℝ)| ≤
      Real.exp (P.σ.zeta * OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.height P T i / 4 / P.σ.n))) := by
  intro P T W z net
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [Matrix.det_mul]
    exact mul_ne_zero (net.leg_good P.star j).det_ne (net.via_good P.star).det_ne
  · intro i hi j
    simp only [OAI.NumberTheory.ABC.Transport.red_mul, net.leg_cong i hi]
  · intro i j row col
    exact (((net.leg_good i j).row.mul (net.via_good i).row).mono
      (by apply le_of_eq; ring)).entry_le row col
