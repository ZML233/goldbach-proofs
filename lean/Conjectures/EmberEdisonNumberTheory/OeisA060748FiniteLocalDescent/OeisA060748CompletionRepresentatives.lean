import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsDedekindDomain
open scoped WithZero

variable {A K : Type*} [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]

noncomputable def localizationToCompletionIntegers (v : HeightOneSpectrum A) :
    v.valuationSubringAtPrime K →+* v.adicCompletionIntegers K :=
  ((algebraMap K (v.adicCompletion K)).comp (v.valuationSubringAtPrime K).toSubring.subtype).codRestrict
    (v.adicCompletionIntegers K) fun x => by
      let k : K := x
      have hx : k ∈ v.valuationSubringAtPrime K := x.property
      rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff] at hx
      change Valued.v (k : v.adicCompletion K) ≤ 1
      exact (v.valuedAdicCompletion_eq_valuation' k).trans_le hx

@[simp]
theorem localizationToCompletionIntegers_algebraMap (v : HeightOneSpectrum A) (a : A) :
    localizationToCompletionIntegers (K := K) v (algebraMap A (v.valuationSubringAtPrime K) a) =
      algebraMap A (v.adicCompletionIntegers K) a := by
  rfl

theorem completionInteger_dvd_sub_localization (v : HeightOneSpectrum A)
    {m : v.adicCompletionIntegers K} (hm : m ≠ 0) (x : v.adicCompletionIntegers K) :
    ∃ y : v.valuationSubringAtPrime K, m ∣ x - localizationToCompletionIntegers v y := by
  let C := v.adicCompletion K
  let V : Valuation C ℤᵐ⁰ := Valued.v
  let f := algebraMap K C
  have hmC : (m : C) ≠ 0 := fun h => hm (Subtype.ext h)
  have hvpos : 0 < V (m : C) := V.pos_iff.mpr hmC
  have hopen : IsOpen {y : C | V.restrict ((x : C) - y) < V.restrict (m : C)} :=
    (Valued.isOpen_ball C (V.restrict (m : C))).preimage (continuous_const.sub continuous_id)
  have hx0 : V.restrict ((x : C) - x) < V.restrict (m : C) :=
    V.restrict_lt_iff.mpr (by simpa only [sub_self, map_zero] using hvpos)
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap (K := K)).exists_mem_open hopen ⟨x, hx0⟩
  have hsmall : V ((x : C) - f y) < V (m : C) := V.restrict_lt_iff.mp hy
  have hyval : V (f y) ≤ 1 := by
    have h := V.map_sub (x : C) ((x : C) - f y)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le x.property (hsmall.le.trans m.property))
  have hyint : y ∈ v.valuationSubringAtPrime K := by
    rw [v.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff]
    exact (v.valuedAdicCompletion_eq_valuation' y).symm.trans_le hyval
  have hdiv : ((x : C) - f y) / (m : C) ∈ v.adicCompletionIntegers K := by
    change V (((x : C) - f y) / (m : C)) ≤ 1
    rw [V.map_div]
    exact (div_le_one₀ hvpos).mpr hsmall.le
  refine ⟨⟨y, hyint⟩, ⟨⟨_, hdiv⟩, ?_⟩⟩
  apply Subtype.ext
  change (x : C) - f y = (m : C) * (((x : C) - f y) / (m : C))
  rw [mul_comm, div_mul_cancel₀ _ hmC]

end OEIS.A060748
