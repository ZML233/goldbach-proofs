import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlacePadRadiusPow : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes), let e : ℕ := (Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K); let padR : ℝ := Real.exp (-Real.log (p.val : ℝ) / (e : ℝ)); padR ^ e = ‖(p.val : Conjectures.Bsd.SeedPlace.Cp p)‖) := by
  classical
  intro K _ _ _ p
  dsimp only
  haveI : (Ideal.span {(p.val : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast p.prop.ne_zero)).mpr (Nat.prime_iff_prime_int.mp p.prop)
  have hpos : 0 < (Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) :=
    Nat.pos_of_ne_zero (Ideal.ramificationIdxIn_ne_zero (G := Gal(K / ℚ)) (p := Ideal.span {(p.val : ℤ)}))
  have he : (((Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hcp : ‖(p.val : Conjectures.Bsd.SeedPlace.Cp p)‖ = (p.val : ℝ)⁻¹ := by
    have h1 := PadicComplex.norm_extends' (p := p.val) ((p.val : ℕ) : ℚ_[p.val])
    rw [Padic.norm_p] at h1
    simpa using h1
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ he, Real.exp_neg, Real.exp_log, hcp]
  exact_mod_cast p.prop.pos
