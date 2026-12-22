import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.FinCases

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

theorem primitive_cubic_iff_fraction_field {R K : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (a b c : R) :
    (∃ x y z : R, (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      a * x ^ 3 + b * y ^ 3 + c * z ^ 3 = 0) ↔
    (∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      algebraMap R K a * x ^ 3 + algebraMap R K b * y ^ 3 + algebraMap R K c * z ^ 3 = 0) := by
  constructor
  · rintro ⟨x, y, z, hunit, heq⟩
    refine ⟨algebraMap R K x, algebraMap R K y, algebraMap R K z, ?_, ?_⟩
    · have nonzero {u : R} (h : IsUnit u) : algebraMap R K u ≠ 0 :=
        (h.map (algebraMap R K)).ne_zero
      exact hunit.imp nonzero (fun h => h.imp nonzero nonzero)
    · simpa only [map_add, map_mul, map_pow, map_zero] using congrArg (algebraMap R K) heq
  · rintro ⟨x, y, z, hnz, heq⟩
    let f : Fin 3 → K := Fin.cases x (Fin.cases y (fun _ => z))
    obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
      rcases hnz with hx | hy | hz
      · exact ⟨0, hx⟩
      · exact ⟨1, hy⟩
      · exact ⟨2, hz⟩
    let v := ValuationRing.valuation R K
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => v (f k))
      ⟨(0 : Fin 3), Finset.mem_univ _⟩
    have hiv : 0 < v (f i) := (v.pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ _))
    have hi₀ : f i ≠ 0 := v.pos_iff.mp hiv
    have hdiv (k : Fin 3) : ∃ w : R, algebraMap R K w = f k / f i :=
      (ValuationRing.mem_integer_iff R K _).mp (by
        change v (f k / f i) ≤ 1
        rw [v.map_div]
        exact (div_le_one₀ hiv).mpr (hi k (Finset.mem_univ _)))
    choose u hu using hdiv
    have hui : u i = 1 := (IsFractionRing.injective R K) (by
      rw [hu, div_self hi₀, map_one])
    have one_coordinate (k : Fin 3) (hk : u k = 1) :
        IsUnit (u 0) ∨ IsUnit (u 1) ∨ IsUnit (u 2) := by
      fin_cases k
      · exact Or.inl (hk.symm ▸ isUnit_one)
      · exact Or.inr (Or.inl (hk.symm ▸ isUnit_one))
      · exact Or.inr (Or.inr (hk.symm ▸ isUnit_one))
    refine ⟨u 0, u 1, u 2, one_coordinate i hui, ?_⟩
    have hx : algebraMap R K (u 0) = x / f i := hu 0
    have hy : algebraMap R K (u 1) = y / f i := hu 1
    have hz : algebraMap R K (u 2) = z / f i := hu 2
    apply IsFractionRing.injective R K
    simp only [map_add, map_mul, map_pow, map_zero, hx, hy, hz, div_pow,
      ← mul_div_assoc, ← add_div, heq, zero_div]

end OEIS.A060748
