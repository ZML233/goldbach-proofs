import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlacePadRadiusLt : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes), Real.exp (-Real.log (p.val : ℝ) / (((Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) : ℕ) : ℝ)) < 1) := by
  classical
  intro K _ _ _ p
  haveI : (Ideal.span {(p.val : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast p.prop.ne_zero)).mpr (Nat.prime_iff_prime_int.mp p.prop)
  have hpos : 0 < (Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) :=
    Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(K / ℚ)) (p := Ideal.span {(p.val : ℤ)}))
  rw [Real.exp_lt_one_iff]
  apply div_neg_of_neg_of_pos
  · exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast p.prop.one_lt))
  · exact_mod_cast hpos
