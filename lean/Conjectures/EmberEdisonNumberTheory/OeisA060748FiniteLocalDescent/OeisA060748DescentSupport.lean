import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748CubicFractionField
import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748CubicRescaling
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.LinearCombination

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

open IsLocalRing

private theorem no_primitive_cubic_exponents_one_two {R : Type*}
    [CommRing R] [IsDomain R] [IsLocalRing R] {π : R}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R)) (b c : Rˣ) :
    ¬ ∃ x y z : R, (residue R x ≠ 0 ∨ residue R y ≠ 0 ∨ residue R z ≠ 0) ∧
      x ^ 3 + π * (b : R) * y ^ 3 + π ^ 2 * (c : R) * z ^ 3 = 0 := by
  rintro ⟨x, y, z, hprim, heq⟩
  have hπ₀ : residue R π = 0 := by
    apply (residue_eq_zero_iff _).mpr
    rw [hgen]
    exact Ideal.mem_span_singleton_self π
  have hdvd {u : R} (hu : residue R u = 0) : π ∣ u := by
    apply Ideal.mem_span_singleton.mp
    rw [← hgen]
    exact (residue_eq_zero_iff _).mp hu
  have hzero (a : Rˣ) (u : R) (hu : residue R (a : R) * (residue R u) ^ 3 = 0) :
      residue R u = 0 :=
    (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp hu).resolve_left ((residue_ne_zero_iff_isUnit _).mpr a.isUnit))
  have hx₀ : residue R x = 0 := by
    apply hzero 1
    simpa [map_add, map_mul, map_pow, hπ₀] using congrArg (residue R) heq
  obtain ⟨x₀, hx⟩ := hdvd hx₀
  have heq₁ : π ^ 2 * x₀ ^ 3 + (b : R) * y ^ 3 + π * (c : R) * z ^ 3 = 0 := by
    have h : π * (π ^ 2 * x₀ ^ 3 + (b : R) * y ^ 3 + π * (c : R) * z ^ 3) = 0 := by
      rw [hx] at heq
      linear_combination heq
    exact (mul_eq_zero.mp h).resolve_left hπ
  have hy₀ : residue R y = 0 := by
    apply hzero b
    simpa [map_add, map_mul, map_pow, hπ₀] using congrArg (residue R) heq₁
  obtain ⟨y₀, hy⟩ := hdvd hy₀
  have heq₂ : π * x₀ ^ 3 + π ^ 2 * (b : R) * y₀ ^ 3 + (c : R) * z ^ 3 = 0 := by
    have h : π * (π * x₀ ^ 3 + π ^ 2 * (b : R) * y₀ ^ 3 + (c : R) * z ^ 3) = 0 := by
      rw [hy] at heq₁
      linear_combination heq₁
    exact (mul_eq_zero.mp h).resolve_left hπ
  have hz₀ : residue R z = 0 := by
    apply hzero c
    simpa [map_add, map_mul, map_pow, hπ₀] using congrArg (residue R) heq₂
  simpa [hx₀, hy₀, hz₀] using hprim

theorem cubic_normalized_valuations_eq_zero_of_unit_total {R F : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {π : R}
    (hπ : π ≠ 0) (hgen : maximalIdeal R = Ideal.span ({π} : Set R))
    (r s : Fin 3) (he : (r.val + s.val) % 3 = 0) (b c : Rˣ)
    (hpoint : lambdaCubicHasPoint
      ((algebraMap R F π) ^ r.val * algebraMap R F (b : R))
      ((algebraMap R F π) ^ s.val * algebraMap R F (c : R))) :
    r.val = 0 ∧ s.val = 0 := by
  have hr := r.isLt
  have hs := s.isLt
  by_contra h
  have hc : (r.val = 1 ∧ s.val = 2) ∨ (r.val = 2 ∧ s.val = 1) := by omega
  have hprim := (primitive_cubic_iff_fraction_field (K := F) 1
    (π ^ r.val * (b : R)) (π ^ s.val * (c : R))).symm
  simp only [map_one, one_mul, map_mul, map_pow, ← residue_ne_zero_iff_isUnit] at hprim
  obtain ⟨x, y, z, hunit, heq⟩ := hprim.mp hpoint
  rcases hc with ⟨hrr, hss⟩ | ⟨hrr, hss⟩
  · exact no_primitive_cubic_exponents_one_two hπ hgen b c
      ⟨x, y, z, hunit, by simpa [hrr, hss, pow_one] using heq⟩
  · apply no_primitive_cubic_exponents_one_two hπ hgen c b
    refine ⟨x, z, y, ?_, ?_⟩
    · simpa only [or_comm, or_left_comm, or_assoc] using hunit
    · simpa [hrr, hss, pow_one, add_comm, add_left_comm, add_assoc] using heq

end OEIS.A060748
