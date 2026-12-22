import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748GlobalCandidates

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField

theorem lambdaCubicHasPoint_total_cube_rescale {F : Type*} [Field F] (a m u : F)
    (hu : u ≠ 0) :
    lambdaCubicHasPoint (a * u ^ 3) (m / (a * u ^ 3)) ↔
      lambdaCubicHasPoint a (m / a) := by
  rw [div_mul_eq_div_div, div_eq_mul_inv (m / a), ← inv_pow]
  exact lambdaCubicHasPoint_cube_rescale a (m / a) u u⁻¹ hu (inv_ne_zero hu)

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

def eisensteinDescentRepresentative {ω : K} (hω : IsPrimitiveRoot ω 3)
    (S : Finset (𝓞 K)) (i : Fin 3) (e : S → Fin 3) : 𝓞 K :=
  hω.toInteger ^ i.val * (∏ p : S, (p.val : 𝓞 K) ^ (e p).val)

omit [NumberField K] [IsCyclotomicExtension {3} ℚ K] in

theorem card_eisensteinDescentExponents (S : Finset (𝓞 K)) :
    Nat.card (Fin 3 × (S → Fin 3)) = 3 ^ (S.card + 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, pow_succ']

theorem descent_coefficient_has_locally_soluble_representative
    [NormalizationMonoid (𝓞 K)] {ω : K} (hω : IsPrimitiveRoot ω 3)
    {a m : 𝓞 K} (ha : a ≠ 0) (S : Finset (𝓞 K))
    (hS : ∀ p : 𝓞 K, Prime p → p ∣ m → normalize p = p → p ∈ S)
    (hpoint : ∀ v : HeightOneSpectrum (𝓞 K),
      let f := algebraMap (𝓞 K) (v.adicCompletion K)
      lambdaCubicHasPoint (f a) (f m / f a)) :
    ∃ (i : Fin 3) (e : S → Fin 3), let b := eisensteinDescentRepresentative hω S i e
      b ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K),
        let f := algebraMap (𝓞 K) (v.adicCompletion K)
        lambdaCubicHasPoint (f b) (f m / f b) := by
  obtain ⟨i, e, t, ht, he⟩ := descent_coefficient_has_finite_representative hω ha S hS hpoint
  let e' : S → Fin 3 := fun p => e p.val
  let b := eisensteinDescentRepresentative hω S i e'
  have hb : a = b * t ^ 3 := by
    change a = (hω.toInteger ^ i.val * ∏ p : S, p.val ^ (e p.val).val) * t ^ 3
    rw [Finset.prod_coe_sort S (fun p : 𝓞 K => p ^ (e p).val)]
    exact he
  refine ⟨i, e', ?_, ?_⟩
  · change b ≠ 0
    intro hzero
    exact ha (by simpa only [hzero, zero_mul] using hb)
  · intro v
    let f := algebraMap (𝓞 K) (v.adicCompletion K)
    have ht' : f t ≠ 0 := by
      simpa only [f, map_zero] using (FaithfulSMul.algebraMap_injective (𝓞 K) (v.adicCompletion K)).ne ht
    have hb' : f a = f b * (f t) ^ 3 := by rw [hb, map_mul, map_pow]
    have h := hpoint v
    change lambdaCubicHasPoint (f a) (f m / f a) at h
    rw [hb'] at h
    exact (lambdaCubicHasPoint_total_cube_rescale (f b) (f m) (f t) ht').mp h

end OEIS.A060748
