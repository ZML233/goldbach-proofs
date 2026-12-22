import Mathlib

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanGaussianPowerCertificate : ∀ (n : ℕ) (x y : ℤ), (⟨23, 230⟩ : GaussianInt) ^ n = ⟨x, y⟩ →
      (⟨((92 / 1000 : ℚ) : ℝ), ((92 / 100 : ℚ) : ℝ)⟩ : ℂ) ^ n =
        ⟨(((x : ℚ) / 250 ^ n) : ℝ), (((y : ℚ) / 250 ^ n) : ℝ)⟩ := by
  intro n x y h
  have base : (⟨((92 / 1000 : ℚ) : ℝ), ((92 / 100 : ℚ) : ℝ)⟩ : ℂ) =
      ((⟨23, 230⟩ : GaussianInt) : ℂ) / ((250 : ℝ) : ℂ) := by
    rw [div_eq_mul_inv (_ : ℂ), ← Complex.ofReal_inv]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex] <;> norm_num [Complex.mul_re, Complex.mul_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  rw [base, div_pow, ← Complex.ofReal_pow]
  have hp := congrArg GaussianInt.toComplex h
  rw [map_pow] at hp
  change GaussianInt.toComplex _ ^ n / _ = _
  rw [hp]
  change ((⟨x,y⟩ : GaussianInt) : ℂ) / _ = _
  rw [div_eq_mul_inv (_ : ℂ), ← Complex.ofReal_inv]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex] <;> norm_num [Complex.mul_re, Complex.mul_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex, div_eq_mul_inv]
