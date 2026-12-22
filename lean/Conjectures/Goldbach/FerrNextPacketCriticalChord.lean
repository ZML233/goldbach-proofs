import Mathlib

theorem Conjectures.Goldbach.FerrNextPacketCriticalChord : (by
  classical
  exact ∀ (γ : ℕ → ℝ) (j k : ℕ),
    let ρ := fun a => (1:ℂ) / 2 + (γ a : ℂ) * Complex.I
    let H := fun (a : ℕ) (t : ℝ) => Complex.exp (ρ a * (t:ℂ)) / ρ a
    ∀ t h : ℝ,
    ‖(Real.exp (-h) : ℂ) * (star (H j (t+h)) * H k (t+h)) - star (H j t) * H k t‖ ^ 2 =
    4 * ‖star (H j t) * H k t‖ ^ 2 * Real.sin ((γ k - γ j) * h / 2) ^ 2) := by
  classical
  intro γ j k ρ H t h
  have hshift : (Real.exp (-h) : ℂ) * (star (H j (t + h)) * H k (t + h)) =
      Complex.exp ((((γ k - γ j) * h : ℝ) : ℂ) * Complex.I) * (star (H j t) * H k t) := by
    dsimp only [H, ρ]
    have hconj : ∀ a : ℕ, ∀ s : ℝ,
        star (Complex.exp (((1 : ℂ) / 2 + (γ a : ℂ) * Complex.I) * (s : ℂ))) =
        Complex.exp (((1 : ℂ) / 2 - (γ a : ℂ) * Complex.I) * (s : ℂ)) := by
      intro a s
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    rw [star_div₀, star_div₀, hconj j (t + h), hconj j t, Complex.ofReal_exp, Complex.ofReal_neg]
    have hexp :
        Complex.exp (-↑h) *
          (Complex.exp (((1 : ℂ) / 2 - (γ j : ℂ) * Complex.I) * ((t + h : ℝ) : ℂ)) *
           Complex.exp (((1 : ℂ) / 2 + (γ k : ℂ) * Complex.I) * ((t + h : ℝ) : ℂ))) =
        Complex.exp ((((γ k - γ j) * h : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((1 : ℂ) / 2 - (γ j : ℂ) * Complex.I) * (t : ℂ)) *
           Complex.exp (((1 : ℂ) / 2 + (γ k : ℂ) * Complex.I) * (t : ℂ))) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc, ← mul_div_assoc, hexp]
  rw [hshift]
  set θ := (γ k - γ j) * h
  have hfac : Complex.exp ((θ : ℂ) * Complex.I) * (star (H j t) * H k t) - star (H j t) * H k t =
      (Complex.exp ((θ : ℂ) * Complex.I) - 1) * (star (H j t) * H k t) := by ring
  rw [hfac, norm_mul, mul_pow]
  have hchord : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.cos_two_mul (θ / 2)
    have h3 := Real.sin_sq_add_cos_sq (θ / 2)
    have h4 : 2 * (θ / 2) = θ := by ring
    rw [h4] at h2
    nlinarith
  rw [hchord]
  ring
