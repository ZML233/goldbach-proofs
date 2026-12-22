import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748GlobalLocalRepresentatives

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent : (∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
      [NormalizationMonoid (NumberField.RingOfIntegers K)]
      (ω : K) (hω : IsPrimitiveRoot ω 3) (a m : NumberField.RingOfIntegers K),
      a ≠ 0 → ∀ (S : Finset (NumberField.RingOfIntegers K)),
      (∀ p : NumberField.RingOfIntegers K, Prime p → p ∣ m → normalize p = p → p ∈ S) →
      let R := NumberField.RingOfIntegers K
      let localPoint := fun b : R =>
        ∀ v : IsDedekindDomain.HeightOneSpectrum R,
          let f := algebraMap R (v.adicCompletion K)
          ∃ x y z : v.adicCompletion K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
            x ^ 3 + f b * y ^ 3 + (f m / f b) * z ^ 3 = 0
      localPoint a →
        ∃ (i : Fin 3) (e : S → Fin 3), let b :=
          hω.toInteger ^ i.val * ((Finset.univ : Finset S).prod
            (fun p => (p.val : R) ^ (e p).val))
        b ≠ 0 ∧ localPoint b) := by
  intro K _ _ _ _ ω hω a m ha S hS R localPoint hpoint
  simpa only [OEIS.A060748.eisensteinDescentRepresentative,
    OEIS.A060748.lambdaCubicHasPoint] using
    OEIS.A060748.descent_coefficient_has_locally_soluble_representative hω ha S hS hpoint
