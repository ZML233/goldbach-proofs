import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.Tactic.NormNum
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748CompletionRepresentatives
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748EisensteinModNine
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748LocalizationModPow

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain IsLocalRing NumberField
open scoped NumberField WithZero

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

noncomputable def eisensteinPrime {ω : K} (hω : IsPrimitiveRoot ω 3) :
    HeightOneSpectrum (𝓞 K) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨Ideal.span {hω.toInteger - 1},
    IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' 3 hω,
    Ideal.span_singleton_eq_bot.not.mpr hω.zeta_sub_one_prime'.ne_zero⟩

theorem eisensteinCompletionRoot_relation {ω : K} (hω : IsPrimitiveRoot ω 3) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let w := algebraMap (𝓞 K) R hω.toInteger
    w ^ 2 + w + 1 = 0 := by
  dsimp only
  have hO : hω.toInteger ^ 2 + hω.toInteger + 1 = 0 := by
    simpa only [IsCyclotomicExtension.Rat.Three.coe_eta] using
      IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one hω
  simpa only [map_add, map_pow, map_one, map_zero] using
    congrArg (algebraMap (𝓞 K) ((eisensteinPrime hω).adicCompletionIntegers K)) hO

theorem eisensteinCompletionRoot_sub_one_mem_maximalIdeal {ω : K} (hω : IsPrimitiveRoot ω 3) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    1 - algebraMap (𝓞 K) R hω.toInteger ∈ maximalIdeal R := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let f := algebraMap (𝓞 K) R
  let V : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  change 1 - f hω.toInteger ∈ maximalIdeal R
  rw [← f.map_one, ← f.map_sub]
  apply V.mem_maximalIdeal_iff.mpr
  change Valued.v (f (1 - hω.toInteger) : v.adicCompletion K) < 1
  have hvalue : Valued.v (f (1 - hω.toInteger) : v.adicCompletion K) =
      v.intValuation (1 - hω.toInteger) := by
    exact (v.valuedAdicCompletion_eq_valuation'
      (algebraMap (𝓞 K) K (1 - hω.toInteger))).trans
      (v.valuation_of_algebraMap (K := K) (1 - hω.toInteger))
  rw [hvalue, v.intValuation_lt_one_iff_mem]
  change 1 - hω.toInteger ∈ Ideal.span {hω.toInteger - 1}
  exact Ideal.mem_span_singleton.mpr ⟨-1, by rw [mul_neg_one, neg_sub]⟩

theorem eisensteinCompletionModNineRep_surjective {ω : K} (hω : IsPrimitiveRoot ω 3) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    Function.Surjective (fun p : Fin 9 × Fin 9 =>
      Ideal.Quotient.mk (Ideal.span ({(9 : R)} : Set R))
        (algebraMap (𝓞 K) R (eisensteinModNineRep hω p))) := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let I := Ideal.span ({(9 : R)} : Set R)
  let f := algebraMap (𝓞 K) R
  let g := localizationToCompletionIntegers (K := K) v
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  change Function.Surjective (fun p : Fin 9 × Fin 9 => Ideal.Quotient.mk I (f (eisensteinModNineRep hω p)))
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h9 : (9 : R) ≠ 0 := by
    have h9O : (9 : 𝓞 K) ≠ 0 := by norm_num
    simpa only [map_ofNat, map_zero] using (FaithfulSMul.algebraMap_injective (𝓞 K) R).ne h9O
  obtain ⟨y, hy⟩ := completionInteger_dvd_sub_localization v h9 x
  have hcop (s : v.asIdeal.primeCompl) : IsCoprime (s : 𝓞 K) 9 := by
    have hndvd : ¬ hω.toInteger - 1 ∣ (s : 𝓞 K) := by
      intro hdvd
      exact (Ideal.mem_primeCompl_iff.mp s.property) (Ideal.mem_span_singleton.mpr hdvd)
    have h3 := (IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd 3 hω hndvd).symm
    have h3sq : IsCoprime (s : 𝓞 K) ((3 : 𝓞 K) ^ 2) := h3.pow_right
    rwa [show (3 : 𝓞 K) ^ 2 = 9 by norm_num] at h3sq
  obtain ⟨a, ha⟩ := localization_has_representative_mod v.asIdeal.primeCompl 9 hcop y
  have hga : (9 : R) ∣ g y - f a := by
    simpa only [map_sub, map_ofNat, localizationToCompletionIntegers_algebraMap, g, f]
      using map_dvd g ha
  have hxa : (9 : R) ∣ x - f a := by
    rw [← sub_add_sub_cancel x (g y) (f a)]
    exact dvd_add hy hga
  let J := Ideal.span ({(9 : 𝓞 K)} : Set (𝓞 K))
  obtain ⟨p, hp⟩ := (eisensteinModNineRep_bijective hω).surjective (Ideal.Quotient.mk J a)
  have hdiff : (9 : 𝓞 K) ∣ eisensteinModNineRep hω p - a :=
    Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hp)
  have hdiffR : (9 : R) ∣ f (eisensteinModNineRep hω p) - f a := by
    simpa only [map_sub, map_ofNat] using map_dvd f hdiff
  have hpR : Ideal.Quotient.mk I (f (eisensteinModNineRep hω p)) = Ideal.Quotient.mk I (f a) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr hdiffR)
  have hxR : Ideal.Quotient.mk I x = Ideal.Quotient.mk I (f a) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.mem_span_singleton.mpr hxa)
  exact ⟨p, hpR.trans hxR.symm⟩

end OEIS.A060748
