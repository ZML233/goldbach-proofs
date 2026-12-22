import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748CompletionDivisibility
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748LocalSupportCounts
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open UniqueFactorizationMonoid
open scoped WithZero

theorem completion_maximalIdeal_eq_span {A K : Type*} [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (v : HeightOneSpectrum A) {p : A}
    (hp : Prime p) (hspan : v.asIdeal = Ideal.span {p}) :
    let R := v.adicCompletionIntegers K
    maximalIdeal R = Ideal.span {algebraMap A R p} := by
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let f := algebraMap A R
  let V : Valuation C ℤᵐ⁰ := Valued.v
  let g := algebraMap R C
  have hV : V.Integers R := adicCompletionIntegers.integers (v := v) (K := K)
  have hv : V (g (f p)) = WithZero.exp (-1 : ℤ) := calc
    _ = v.intValuation p :=
      (v.valuedAdicCompletion_eq_valuation' (algebraMap A K p)).trans
        (v.valuation_of_algebraMap (K := K) p)
    _ = _ := v.intValuation_singleton hp.ne_zero hspan
  change maximalIdeal R = Ideal.span {f p}
  ext x
  have hmem : x ∈ maximalIdeal R ↔ V (g x) < 1 := V.mem_maximalIdeal_iff
  rw [hmem, Ideal.mem_span_singleton, hV.dvd_iff_le, hv]
  change V (g x) < 1 ↔ V (g x) ≤ WithZero.exp (-1 : ℤ)
  rcases eq_or_ne (V (g x)) 0 with hzero | hzero
  · simp [hzero]
  · set n := WithZero.log (V (g x))
    have hn := WithZero.exp_log hzero
    change WithZero.exp n = V (g x) at hn
    rw [← hn, WithZero.exp_lt_one_iff, WithZero.exp_le_exp]
    omega

theorem factor_count_dvd_three_of_completion_point {A K : Type*}
    [CommRing A] [IsDedekindDomain A] [NormalizationMonoid A] [UniqueFactorizationMonoid A]
    [DecidableEq A] [Field K] [Algebra A K] [IsFractionRing A K]
    {p a m : A} (hp : Prime p) (hpn : normalize p = p) (ha : a ≠ 0) (hm : ¬p ∣ m)
    (v : HeightOneSpectrum A) (hspan : v.asIdeal = Ideal.span {p})
    (hpoint : let R := v.adicCompletionIntegers K
      let C := v.adicCompletion K
      let f := (algebraMap R C).comp (algebraMap A R)
      lambdaCubicHasPoint (f a) (f m / f a)) :
    3 ∣ (normalizedFactors a).count p := by
  let R := v.adicCompletionIntegers K
  let C := v.adicCompletion K
  let f := algebraMap A R
  let g := algebraMap R C
  let π := f p
  have hπ : π ≠ 0 := by
    simpa only [π, map_zero] using (FaithfulSMul.algebraMap_injective A R).ne hp.ne_zero
  have hgen : maximalIdeal R = Ideal.span {π} := completion_maximalIdeal_eq_span v hp hspan
  have hunit (x : A) (hx : ¬p ∣ x) : IsUnit (f x) := by
    apply (notMem_maximalIdeal).mp
    rw [hgen, Ideal.mem_span_singleton]
    have h := completion_map_pow_dvd_iff (K := K) v hspan x 1
    intro hx'
    apply hx
    simpa only [pow_one] using h.mp (by simpa only [pow_one] using hx')
  obtain ⟨n, b, hb, he⟩ := WfDvdMonoid.max_power_factor ha hp.irreducible
  have hcnt : (normalizedFactors a).count p = n := by
    apply count_normalizedFactors_eq hp.irreducible hpn
    · exact ⟨b, he⟩
    · rw [he, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)]
      exact hb
  let B : Rˣ := (hunit b hb).unit
  let M : Rˣ := (hunit m hm).unit
  have hB : (B : R) = f b := IsUnit.unit_spec _
  have hM : (M : R) = f m := IsUnit.unit_spec _
  have ha' : g (f a) = g π ^ n * g (f b) := by simp [he, π]
  have hlocal : lambdaCubicHasPoint (g π ^ n * g (B : R))
      (g (M : R) / (g π ^ n * g (B : R))) := by
    rw [hB, hM, ← ha']
    exact hpoint
  rw [hcnt]
  exact cubic_exponent_dvd_three_of_unit_total hπ hgen n B M hlocal

end OEIS.A060748
