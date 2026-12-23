import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlacePadEPos : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes), 0 < (Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K)) := by
  classical
  intro K _ _ _ p
  haveI : (Ideal.span {(p.val : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast p.prop.ne_zero)).mpr (Nat.prime_iff_prime_int.mp p.prop)
  exact Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(K / ℚ)) (p := Ideal.span {(p.val : ℤ)}))
