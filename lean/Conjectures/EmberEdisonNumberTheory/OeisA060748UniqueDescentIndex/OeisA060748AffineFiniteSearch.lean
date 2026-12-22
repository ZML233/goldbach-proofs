import Conjectures.EmberEdisonNumberTheory.OeisA060748UniqueDescentIndex.OeisA060748AffineDescent
import Conjectures.EmberEdisonNumberTheory.OeisA060748UniqueDescentIndex.OeisA060748FractionalDescentRepresentatives

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

theorem affine_cubic_descent_in_finite_search
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    [NormalizationMonoid (𝓞 K)] {ω x y : K} (hω : IsPrimitiveRoot ω 3)
    (m : 𝓞 K) (hm : m ≠ 0) (hxy : x ^ 3 + y ^ 3 = algebraMap (𝓞 K) K m)
    (S : Finset (𝓞 K))
    (hS : ∀ p : 𝓞 K, Prime p → p ∣ m → normalize p = p → p ∈ S) :
    ∃ (i : Fin 3) (e : S → Fin 3) (t : K), t ≠ 0 ∧
      let b := eisensteinDescentRepresentative hω S i e
      ω * (x + ω * y) / (x + y) = algebraMap (𝓞 K) K b * t ^ 3 ∧
        ∀ v : HeightOneSpectrum (𝓞 K),
          let f := algebraMap (𝓞 K) (v.adicCompletion K)
          lambdaCubicHasPoint (f b) (f m / f b) := by
  have hmK : algebraMap (𝓞 K) K m ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective (𝓞 K) K).ne hm
  obtain ⟨ha, hlocal⟩ := affine_cubic_gives_diagonal_point hω hmK hxy
  refine fractional_descent_coefficient_has_finite_representative hω _ ha m S hS ?_
  intro v
  simpa only [← IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)] using
    hlocal (algebraMap K (v.adicCompletion K))

end OEIS.A060748
