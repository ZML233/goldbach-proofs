import Mathlib

theorem Conjectures.CenterManuscripts.PlaneCommonDenominator : (by
  classical
  exact ∀ p : MvPolynomial (Fin 2) ℚ, ∃ (q : MvPolynomial (Fin 2) ℤ) (m : ℚ), m ≠ 0 ∧ MvPolynomial.map (Int.castRingHom ℚ) q = MvPolynomial.C m * p) := by
  intro p
  have clearDen : ∃ (q : MvPolynomial (Fin 2) ℤ) (d : ℕ), d ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) q = MvPolynomial.C (d : ℚ) * p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨MvPolynomial.C a.num, a.den, a.den_ne_zero, ?_⟩
      have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
      have ha : (a.num : ℚ) = a * (a.den : ℚ) := (div_eq_iff hd).mp a.num_div_den
      rw [MvPolynomial.map_C, ← map_mul, mul_comm (a.den : ℚ) a]
      exact congrArg MvPolynomial.C ha
    | add p r hp hr =>
      obtain ⟨q, d, hd, hq⟩ := hp
      obtain ⟨s, e, he, hs⟩ := hr
      refine ⟨MvPolynomial.C (e : ℤ) * q + MvPolynomial.C (d : ℤ) * s,
        d*e, mul_ne_zero hd he, ?_⟩
      have castC (k : ℕ) :
          MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.C (k : ℤ) : MvPolynomial (Fin 2) ℤ) =
            MvPolynomial.C (k : ℚ) := by simp
      simp only [map_add, map_mul, castC, hq, hs, Nat.cast_mul]
      ring
    | mul_X p i hp =>
      obtain ⟨q, d, hd, hq⟩ := hp
      refine ⟨q * MvPolynomial.X i, d, hd, ?_⟩
      rw [map_mul, hq, MvPolynomial.map_X, mul_assoc]
  obtain ⟨q, d, hd, hq⟩ := clearDen
  exact ⟨q, (d : ℚ), by exact_mod_cast hd, hq⟩
