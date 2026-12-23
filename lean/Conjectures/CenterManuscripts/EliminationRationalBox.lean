import Mathlib

open Polynomial
theorem Conjectures.CenterManuscripts.EliminationRationalBox : (by
  classical
  exact ∀ (f : Polynomial ℤ) (x : ℚ), f ≠ 0 → Polynomial.aeval x f = 0 → x.num.natAbs ≤ f.trailingCoeff.natAbs ∧ x.den ≤ f.leadingCoeff.natAbs) := by
  classical
  intro f x hf hx
  constructor
  · by_cases h : x = 0
    · simp [h]
    obtain ⟨g, hg⟩ := X_pow_dvd_iff.mpr
      (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree (p := f) hd :
        ∀ d < f.natTrailingDegree, f.coeff d = 0)
    have hc : f.trailingCoeff = g.coeff 0 := by
      change f.coeff f.natTrailingDegree = _
      conv => lhs; arg 1; rw [hg]
      simpa using coeff_X_pow_mul g f.natTrailingDegree 0
    rw [hg, map_mul, map_pow, aeval_X] at hx
    have hr := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ h)
    apply Int.natAbs_le_of_dvd_ne_zero _ (trailingCoeff_ne_zero.mpr hf)
    rw [hc]
    exact (Rat.isFractionRingNum x).symm.dvd.trans (num_dvd_of_is_root hr)
  · rw [← Rat.isFractionRingDen x]
    exact Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root hx) (leadingCoeff_ne_zero.mpr hf)
