import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748GlobalLocalRepresentatives

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

theorem eisenstein_clear_denominator_cube (a : K) (ha : a ≠ 0) :
    ∃ b : 𝓞 K, ∃ t : K, t ≠ 0 ∧ a = algebraMap (𝓞 K) K b * t ^ 3 := by
  obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) a
  let f := algebraMap (𝓞 K) K
  have hy₀ : (y : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero y.property
  have hy : f (y : 𝓞 K) ≠ 0 := by
    simpa only [f, map_zero] using (IsFractionRing.injective (𝓞 K) K).ne hy₀
  change a * f (y : 𝓞 K) = f x at h
  refine ⟨x * (y : 𝓞 K) ^ 2, (f (y : 𝓞 K))⁻¹, inv_ne_zero hy, ?_⟩
  rw [map_mul, map_pow, ← h]
  field_simp [hy] <;> ring

theorem fractional_descent_coefficient_has_finite_representative
    [NormalizationMonoid (𝓞 K)] {ω : K} (hω : IsPrimitiveRoot ω 3)
    (a : K) (ha : a ≠ 0) (m : 𝓞 K) (S : Finset (𝓞 K))
    (hS : ∀ p : 𝓞 K, Prime p → p ∣ m → normalize p = p → p ∈ S)
    (hpoint : ∀ v : HeightOneSpectrum (𝓞 K),
      let f := algebraMap K (v.adicCompletion K)
      lambdaCubicHasPoint (f a) (algebraMap (𝓞 K) (v.adicCompletion K) m / f a)) :
    ∃ (i : Fin 3) (e : S → Fin 3) (t : K), t ≠ 0 ∧
      let b := eisensteinDescentRepresentative hω S i e
      a = algebraMap (𝓞 K) K b * t ^ 3 ∧
        ∀ v : HeightOneSpectrum (𝓞 K),
          let f := algebraMap (𝓞 K) (v.adicCompletion K)
          lambdaCubicHasPoint (f b) (f m / f b) := by
  obtain ⟨b, t, ht, ha'⟩ := eisenstein_clear_denominator_cube a ha
  have hb : b ≠ 0 := by
    intro hz
    exact ha (by simpa [hz] using ha')
  have hpoint' (v : HeightOneSpectrum (𝓞 K)) :
      let f := algebraMap (𝓞 K) (v.adicCompletion K)
      lambdaCubicHasPoint (f b) (f m / f b) := by
    let f := algebraMap (𝓞 K) (v.adicCompletion K)
    let g := algebraMap K (v.adicCompletion K)
    have hgt : g t ≠ 0 := by
      simpa only [map_zero] using g.injective.ne ht
    have hab : g a = f b * (g t) ^ 3 := by
      rw [ha', map_mul, map_pow, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
    have h := hpoint v
    change lambdaCubicHasPoint (g a) (f m / g a) at h
    rw [hab] at h
    exact (lambdaCubicHasPoint_total_cube_rescale (f b) (f m) (g t) hgt).mp h
  obtain ⟨i, e, u, hu, he⟩ := descent_coefficient_has_finite_representative hω hb S hS hpoint'
  let R := eisensteinDescentRepresentative hω S i (fun p => e p.val)
  have hb' : b = R * u ^ 3 := by
    change b = (hω.toInteger ^ i.val * ∏ p : S, p.val ^ (e p.val).val) * u ^ 3
    rw [Finset.prod_coe_sort S (fun p : 𝓞 K => p ^ (e p).val)]
    exact he
  let f := algebraMap (𝓞 K) K
  have hfu : f u ≠ 0 := by
    simpa only [f, map_zero] using (IsFractionRing.injective (𝓞 K) K).ne hu
  refine ⟨i, (fun p => e p.val), f u * t, mul_ne_zero hfu ht, ?_, ?_⟩
  · change a = f R * (f u * t) ^ 3
    rw [ha', hb', map_mul, map_pow, mul_pow, mul_assoc]
  · intro v
    let g := algebraMap (𝓞 K) (v.adicCompletion K)
    have hgu : g u ≠ 0 := by
      simpa only [g, map_zero] using
        (FaithfulSMul.algebraMap_injective (𝓞 K) (v.adicCompletion K)).ne hu
    have hbr : g b = g R * g u ^ 3 := by rw [hb', map_mul, map_pow]
    have h := hpoint' v
    change lambdaCubicHasPoint (g b) (g m / g b) at h
    rw [hbr] at h
    exact (lambdaCubicHasPoint_total_cube_rescale (g R) (g m) (g u) hgu).mp h

end OEIS.A060748
