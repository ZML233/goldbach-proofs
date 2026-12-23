import Mathlib

theorem Conjectures.CenterManuscripts.PlaneVerticalKernel : (by
  classical
  exact ∀ (p : MvPolynomial (Fin 2) ℚ) (x : ℚ), MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X] p = 0 ↔ MvPolynomial.X 0 - MvPolynomial.C x ∣ p) := by
  intro p x
  let R : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)).comp
      (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X])
  have hX (i : Fin 2) : MvPolynomial.X 0 - MvPolynomial.C x ∣
      MvPolynomial.X i - R (MvPolynomial.X i) := by
    fin_cases i <;> simp [R]
  have remainder : MvPolynomial.X 0 - MvPolynomial.C x ∣ p - R p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [R]
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul]
      have split : p * MvPolynomial.X i - R p * R (MvPolynomial.X i) =
          (p - R p) * MvPolynomial.X i + R p * (MvPolynomial.X i - R (MvPolynomial.X i)) := by
        ring
      rw [split]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hX i) _)
  constructor
  · intro h
    unfold R at remainder
    rw [RingHom.comp_apply, h, map_zero, sub_zero] at remainder
    exact remainder
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub]
    simp
