import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Inertia.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

namespace PlaceRamification
/-- For a Galois number field, one common ramification index tests all primes over P. -/
theorem index_one (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (P : Ideal ℤ) [P.IsPrime] :
    Algebra.IsUnramifiedIn (NumberField.RingOfIntegers K) P ↔
      P.ramificationIdxIn (NumberField.RingOfIntegers K) = 1 := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  constructor
  · intro h
    have hn : P.ramificationIdxIn (NumberField.RingOfIntegers K) ≠ 0 :=
      Ideal.ramificationIdxIn_ne_zero Gal(K/ℚ)
    unfold Ideal.ramificationIdxIn at hn ⊢
    split
    · rename_i he
      let _ := he.choose_spec.1
      exact h _ he.choose_spec.2
    · rename_i he
      exact (hn (dite_eq_right he)).elim
  · intro h Q _ hQ
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(K/ℚ)]
    exact h

end PlaceRamification


theorem Conjectures.Goldbach.BsdClosurePlaceUnramIffPadE : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}, Conjectures.Bsd.SeedPlace.Unram K p ↔ (Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) = 1) := by
  intro K _ _ _ p
  have hp := Nat.prime_iff_prime_int.mp p.property
  let _ : (Ideal.span {(p.val : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  exact (NumberField.not_dvd_discr_iff_isUnramifiedIn K (NumberField.RingOfIntegers K) hp).trans
    (PlaceRamification.index_one K _)
