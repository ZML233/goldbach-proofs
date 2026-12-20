import Mathlib

theorem Conjectures.Goldbach.AlgwAsymformEisensteinDivisibilityPinAndFfourCover : (by
  classical
  exact
    let RE := QuadraticAlgebra ℤ (-1) 1
    (∀ c p q z : RE, Prime c → Prime p → c ∣ z → p + c * q = z → Associated p c) ∧
    (∀ c u v : RE, ¬ (Even c.re ∧ Even c.im) →
      ∃ a b : RE, ¬ (Even a.re ∧ Even a.im) ∧ ¬ (Even b.re ∧ Even b.im) ∧
        Even (a.re + (c * b).re - u.re) ∧ Even (a.im + (c * b).im - u.im) ∧ v = v)) := by
  let : Fact (¬ IsSquare (QuadraticAlgebra.discr (-1 : ℤ) 1)) := by
    constructor
    rintro ⟨x, hx⟩
    norm_num [QuadraticAlgebra.discr] at hx
    nlinarith [sq_nonneg x]
  constructor
  · intro c p q z hc hp hz he
    apply Associated.symm
    apply hc.associated_of_dvd hp
    rw [← he] at hz
    exact (dvd_add_left (dvd_mul_right c q)).mp hz
  · intro c u v hc
    by_cases h : Even (u.re - c.re) ∧ Even (u.im - c.im)
    · refine ⟨u - c * ⟨0, 1⟩, ⟨0, 1⟩, ?_, ?_, ?_, ?_, rfl⟩
      · simp [Int.even_iff] at hc h ⊢
        omega
      · simp
      · simp
      · simp
    · refine ⟨u - c, 1, ?_, ?_, ?_, ?_, rfl⟩
      · exact h
      · change ¬ (Even (1 : ℤ) ∧ Even (0 : ℤ))
        simp
      · simp
      · simp
