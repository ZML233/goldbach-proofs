import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Henselian
import Conjectures.EmberEdisonNumberTheory.OeisA060748HenselianFinitePlace.ValuationCompleteness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the A060748 formalization.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain IsLocalRing
open scoped WithZero

 
theorem adicCompletionIntegers_henselianLocalRing {A K : Type*}
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) : HenselianLocalRing (v.adicCompletionIntegers K) := by
  let R := v.adicCompletionIntegers K
  have hComplete : IsAdicComplete (maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
      (K := v.adicCompletion K) (Gamma := ℤᵐ⁰)
  let _ : IsAdicComplete (maximalIdeal R) R := hComplete
  refine { is_henselian := ?_ }
  intro f hf a ha hder
  exact HenselianRing.is_henselian f hf a ha (hder.map (Ideal.Quotient.mk (maximalIdeal R)))

end OEIS.A060748
