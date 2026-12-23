import Conjectures.Goldbach.DswAllOdd.RelayAttach
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Cusp
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Five in CGandGameEngineLearner/goldbach-proofs.
-- Reuse the compatible small-band interface verified with DswResidual.


section
open scoped Classical Polynomial
open Polynomial Filter OddTwin
open Conjectures.Goldbach.DswProp26Analytic

namespace FruitG1Affine.Reduction

theorem five_control (F : Type) [Field F] [Fintype F] (hq : Fintype.card F = 625) :
    FiveControl F := by
  have ho : Odd (Fintype.card F) := by rw [hq]; norm_num
  obtain ⟨ψ,hψ⟩ := exists_nontrivial_addChar (F := F) (ringChar F)
  intro τ δ _ _ _ ρ hρ _
  exact Cusp.low hψ (Cusp.estimates ho hψ) (transfer ho) hρ

end FruitG1Affine.Reduction
end
