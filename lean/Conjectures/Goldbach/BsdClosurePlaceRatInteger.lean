import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNormUnit
import Conjectures.Bsd.ClosurePlaceCpNormLeOneLt

theorem Conjectures.Goldbach.BsdClosurePlaceRatInteger : (by classical exact ∀ {x : ℚ}, (∀ p : Nat.Primes, ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) → ∃ z : ℤ, (z : ℚ) = x) := by
  intro x hx
  have hden : x.den = 1 := by
    by_contra hne
    let p : Nat.Primes := ⟨x.den.minFac, Nat.minFac_prime hne⟩
    have hdvd : p.val ∣ x.den := Nat.minFac_dvd x.den
    have hlt_den : ‖(x.den : Conjectures.Bsd.SeedPlace.Cp p)‖ < 1 := by
      have h := (Conjectures.Bsd.ClosurePlaceCpNormLeOneLt p (x.den : ℤ)).mpr
        (Int.natCast_dvd_natCast.mpr hdvd)
      simpa using h
    have hcop_nat : ¬ p.val ∣ x.num.natAbs :=
      p.property.coprime_iff_not_dvd.mp (x.reduced.coprime_dvd_right hdvd).symm
    have hcop_int : ¬ (p.val : ℤ) ∣ x.num :=
      fun hd => hcop_nat (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
    have hnum : ‖(x.num : Conjectures.Bsd.SeedPlace.Cp p)‖ = 1 :=
      (Conjectures.Bsd.ClosurePlaceCpNormUnit (p := p) (x := x.num)).mpr hcop_int
    have hmul : (x : Conjectures.Bsd.SeedPlace.Cp p) * (x.den : Conjectures.Bsd.SeedPlace.Cp p) =
        (x.num : Conjectures.Bsd.SeedPlace.Cp p) := by
      exact_mod_cast Rat.mul_den_eq_num x
    have hnorm_mul : ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ *
        ‖(x.den : Conjectures.Bsd.SeedPlace.Cp p)‖ = 1 := by
      rw [← norm_mul, hmul, hnum]
    have hden_nonneg : 0 ≤ ‖(x.den : Conjectures.Bsd.SeedPlace.Cp p)‖ := norm_nonneg _
    have hle : ‖(x : Conjectures.Bsd.SeedPlace.Cp p)‖ *
        ‖(x.den : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤
        1 * ‖(x.den : Conjectures.Bsd.SeedPlace.Cp p)‖ :=
      mul_le_mul_of_nonneg_right (hx p) hden_nonneg
    linarith
  exact ⟨x.num, by simpa [hden] using x.num_div_den⟩
