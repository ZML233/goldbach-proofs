import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748UniqueDescentIndex.OeisA060748CanonicalDescentIndex

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748UniqueDescentIndex : (∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
      [NormalizationMonoid (NumberField.RingOfIntegers K)]
      (ω : K) (hω : IsPrimitiveRoot ω 3) (x y : K) (m : NumberField.RingOfIntegers K),
      m ≠ 0 → x ^ 3 + y ^ 3 = algebraMap (NumberField.RingOfIntegers K) K m →
      ∀ (S : Finset (NumberField.RingOfIntegers K)),
      (∀ p : NumberField.RingOfIntegers K, p ∈ S ↔ Prime p ∧ normalize p = p ∧ p ∣ m) →
      let R := NumberField.RingOfIntegers K
      ∃! idx : Fin 3 × (S → Fin 3),
        ∃ t : K, t ≠ 0 ∧
          let b := hω.toInteger ^ idx.1.val * ((Finset.univ : Finset S).prod
            (fun p => (p.val : R) ^ (idx.2 p).val))
          ω * (x + ω * y) / (x + y) = algebraMap R K b * t ^ 3 ∧
          ∀ v : IsDedekindDomain.HeightOneSpectrum R,
            let f := algebraMap R (v.adicCompletion K)
            ∃ X Y Z : v.adicCompletion K, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
              X ^ 3 + f b * Y ^ 3 + (f m / f b) * Z ^ 3 = 0) := by
  intro K _ _ _ _ ω hω x y m hm hxy S hS R
  have hs : S = OEIS.A060748.eisensteinDescentSupport m := by
    ext p
    exact (hS p).trans (OEIS.A060748.mem_eisensteinDescentSupport_iff hm).symm
  subst S
  simpa only [OEIS.A060748.eisensteinDescentRepresentative, OEIS.A060748.lambdaCubicHasPoint]
    using OEIS.A060748.affine_cubic_has_unique_descent_index hω m hm hxy
