import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748HenselianFinitePlace.CompletionHenselian

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748HenselianFinitePlace : (∀ (A K : Type) [CommRing A] [IsDedekindDomain A] [Field K]
      [Algebra A K] [IsFractionRing A K] (v : IsDedekindDomain.HeightOneSpectrum A),
      HenselianLocalRing (v.adicCompletionIntegers K)) := by
  intro A K _ _ _ _ _ v
  exact OEIS.A060748.adicCompletionIntegers_henselianLocalRing v
