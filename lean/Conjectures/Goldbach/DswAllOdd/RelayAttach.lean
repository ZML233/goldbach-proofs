import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Angular
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Cusp
import Conjectures.Goldbach.DswAllOdd.RelayAssemble
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Even
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Attach in CGandGameEngineLearner/goldbach-proofs.
-- Reuse the compatible small-band interface verified with DswResidual.


section
open scoped Classical Polynomial
open Polynomial Filter

namespace FruitG1Affine.Reduction

variable {F : Type} [Field F] [Fintype F] {τ δ : ℝ}

lemma transfer (ho : Odd (Fintype.card F)) :
    MeanTransfer F (Marked F τ δ) := by
  intro a b l e ha hab hal hbe hle he r hr hr4 hr2 hm
  exact of_vanish (FruitG1Affine.Even.transfer F ho ha hab hal hbe hle he hr hr4 hr2 hm)

theorem sieve_off_five (ho : Odd (Fintype.card F)) (ht : 0 < τ) (hd : 0 < δ)
    (hq : Fintype.card F = 625 → 1/35 < τ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (s : Fˣ) (h : F[X]),
      Good n s h → Small τ δ n h → rel n s h ≤ ε := by
  refine sieve_at ho ht hd ?_ ε hε
  by_cases h : Fintype.card F = 625
  · exact angular_open (transfer ho) (upper_control F ho) (hq h)
  · exact angular (transfer ho) (upper_control F ho) ht (fun he => (h he).elim)

def FiveControl (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ τ δ : ℝ, 0 < τ → τ ≤ 1/35 → 0 < δ →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/35 → LowFive (Marked F τ δ) ρ

theorem sieve_from_five (ho : Odd (Fintype.card F))
    (hf : Fintype.card F = 625 → FiveControl F) : Sieved F := by
  intro τ ε δ ht hε hd
  rcases lt_or_ge (1/35 : ℝ) τ with hw|hw
  · exact sieve_off_five ho ht hd (fun _ => hw) ε hε
  · exact sieve_at ho ht hd
      (angular (transfer ho) (upper_control F ho) ht (fun h => hf h τ δ ht hw hd)) ε hε

end FruitG1Affine.Reduction
end
