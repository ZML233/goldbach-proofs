import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748GlobalSupport
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748CubeSupport
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField

theorem descent_coefficient_has_finite_representative {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] [NormalizationMonoid (𝓞 K)] {ω : K} (hω : IsPrimitiveRoot ω 3)
    {a m : 𝓞 K} (ha : a ≠ 0) (S : Finset (𝓞 K))
    (hS : ∀ p : 𝓞 K, Prime p → p ∣ m → normalize p = p → p ∈ S)
    (hpoint : ∀ v : HeightOneSpectrum (𝓞 K),
      let f := algebraMap (𝓞 K) (v.adicCompletion K)
      lambdaCubicHasPoint (f a) (f m / f a)) :
    ∃ i : Fin 3, ∃ e : 𝓞 K → Fin 3, ∃ t : 𝓞 K, t ≠ 0 ∧
      a = hω.toInteger ^ i.val * (∏ p ∈ S, p ^ (e p).val) * t ^ 3 := by
  classical
  haveI : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  have hsupport (p : 𝓞 K) (hp : p ∉ S) : 3 ∣ (normalizedFactors a).count p := by
    by_cases h : p ∈ normalizedFactors a
    · have hprime : Prime p := prime_of_normalized_factor p h
      have hnorm : normalize p = p := normalize_normalized_factor p h
      have hnot : ¬p ∣ m := fun hdiv => hp (hS p hprime hdiv hnorm)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {p},
        Ideal.isPrime_span_singleton_of_prime hprime,
        Ideal.span_singleton_eq_bot.not.mpr hprime.ne_zero⟩
      exact factor_count_dvd_three_of_completion_point hprime hnorm ha hnot v rfl (hpoint v)
    · simp [Multiset.count_eq_zero_of_notMem h]
  obtain ⟨u, e, t, ht⟩ := cube_class_representative_of_supported_counts ha S hsupport
  obtain ⟨i, z, hz⟩ := eisenstein_global_unit_cube_class hω u
  have heq : a = hω.toInteger ^ i.val * (∏ p ∈ S, p ^ (e p).val) * (z * t) ^ 3 := by
    rw [ht, hz, mul_pow]
    ac_rfl
  refine ⟨i, e, z * t, ?_, heq⟩
  intro hzero
  exact ha (by simpa [hzero] using heq)

end OEIS.A060748
