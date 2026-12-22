import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748EisensteinCompletion
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748LambdaUnitTest

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField WithZero

theorem completion_map_pow_dvd_iff {A K : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (v : HeightOneSpectrum A) {π : A}
    (hπ : v.asIdeal = Ideal.span {π}) (a : A) (n : ℕ) :
    (algebraMap A (v.adicCompletionIntegers K) π) ^ n ∣
        algebraMap A (v.adicCompletionIntegers K) a ↔ π ^ n ∣ a := by
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let f := algebraMap A R
  let V : Valuation C ℤᵐ⁰ := Valued.v
  have hπ₀ : π ≠ 0 := by
    intro h
    exact v.ne_bot (hπ.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hvalue (x : A) : V (algebraMap R C (f x)) = v.intValuation x :=
    (v.valuedAdicCompletion_eq_valuation' (algebraMap A K x)).trans
      (v.valuation_of_algebraMap (K := K) x)
  have hpow : (WithZero.exp (-1 : ℤ)) ^ n = WithZero.exp (-(n : ℤ)) := by
    rw [← WithZero.exp_nsmul]
    simp
  have hV : V.Integers R := adicCompletionIntegers.integers (v := v) (K := K)
  change f π ^ n ∣ f a ↔ _
  rw [← f.map_pow, hV.dvd_iff_le, hvalue a, hvalue (π ^ n),
    map_pow, v.intValuation_singleton hπ₀ hπ, hpow, v.intValuation_le_pow_iff_mem,
    hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

private theorem eisenstein_prime_span {ω : K} (hω : IsPrimitiveRoot ω 3) :
    (eisensteinPrime hω).asIdeal = Ideal.span ({1 - hω.toInteger} : Set (𝓞 K)) := by
  change Ideal.span ({hω.toInteger - 1} : Set (𝓞 K)) = _
  rw [← neg_sub, Ideal.span_singleton_neg]

theorem eisenstein_completion_isUnit_iff_divideLambda_eq_none {ω : K}
    (hω : IsPrimitiveRoot ω 3) (p : ℤ × ℤ) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    IsUnit (algebraMap (𝓞 K) R ((p.1 : 𝓞 K) + p.2 * hω.toInteger)) ↔
      divideLambda p = none := by
  let v := eisensteinPrime hω
  let R := v.adicCompletionIntegers K
  let a : 𝓞 K := (p.1 : 𝓞 K) + p.2 * hω.toInteger
  change IsUnit (algebraMap (𝓞 K) R a) ↔ divideLambda p = none
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v (algebraMap (𝓞 K) K a : v.adicCompletion K) = 1 ↔ _
  rw [v.valuedAdicCompletion_eq_valuation', v.valuation_of_algebraMap,
    intValuation_eq_one_iff, eisenstein_prime_span hω,
    divideLambda_eq_none_iff hω, Ideal.mem_span_singleton]

def divideLambdaPow (n : ℕ) (p : ℤ × ℤ) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
    match divideLambda p with
    | none => false
    | some q => divideLambdaPow n q

theorem divideLambdaPow_correct {ω : K} (hω : IsPrimitiveRoot ω 3) (n : ℕ) (p : ℤ × ℤ) :
    let R := (eisensteinPrime hω).adicCompletionIntegers K
    let f := algebraMap (𝓞 K) R
    divideLambdaPow n p = true ↔
      (1 - f hω.toInteger) ^ n ∣ f ((p.1 : 𝓞 K) + p.2 * hω.toInteger) := by
  let v := eisensteinPrime hω
  let f := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  let π : 𝓞 K := 1 - hω.toInteger
  have hπ : v.asIdeal = Ideal.span {π} := eisenstein_prime_span hω
  have hπ₀ : π ≠ 0 := by
    intro h
    exact v.ne_bot (hπ.trans (Ideal.span_singleton_eq_bot.mpr h))
  change divideLambdaPow n p = true ↔ (1 - f hω.toInteger) ^ n ∣ f _
  rw [← f.map_one, ← f.map_sub, completion_map_pow_dvd_iff v hπ]
  induction n generalizing p with
  | zero => simp [divideLambdaPow]
  | succ n ih =>
    rw [divideLambdaPow]
    cases h : divideLambda p with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hdiv
      apply (divideLambda_eq_none_iff hω p).mp h
      exact (dvd_pow_self π (Nat.succ_ne_zero n)).trans hdiv
    | some q =>
      have hq : (p.1 : 𝓞 K) + p.2 * hω.toInteger =
          π * ((q.1 : 𝓞 K) + q.2 * hω.toInteger) := divideLambda_sound hω h
      rw [hq, pow_succ', mul_dvd_mul_iff_left hπ₀]
      exact ih q

end OEIS.A060748
