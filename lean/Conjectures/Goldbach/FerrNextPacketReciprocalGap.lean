import Mathlib

theorem Conjectures.Goldbach.FerrNextPacketReciprocalGap : (by
  classical
  exact ∀ (γ : ℕ → ℝ) (j k : ℕ),
    let ρ := fun a => (1:ℂ) / 2 + (γ a : ℂ) * Complex.I
    let H := fun (a : ℕ) (t : ℝ) => Complex.exp (ρ a * (t:ℂ)) / ρ a
    |γ k - γ j| * ‖star (H j 0) * H k 0‖ ≤ ‖H j 0‖ + ‖H k 0‖) := by
  classical
  intro γ j k
  dsimp only
  have hH0 : ∀ a : ℕ,
      Complex.exp (((1 : ℂ) / 2 + (γ a : ℂ) * Complex.I) * ((0 : ℝ) : ℂ)) /
        ((1 : ℂ) / 2 + (γ a : ℂ) * Complex.I) =
      ((1 : ℂ) / 2 + (γ a : ℂ) * Complex.I)⁻¹ := by
    intro a
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div]
  simp only [hH0]
  set A : ℝ := ‖(1 : ℂ) / 2 + (γ j : ℂ) * Complex.I‖
  set B : ℝ := ‖(1 : ℂ) / 2 + (γ k : ℂ) * Complex.I‖
  have hA : 0 < A := by
    have hs : A = Real.sqrt (((1 : ℝ) / 2) ^ 2 + (γ j) ^ 2) := by
      dsimp [A]
      have := Complex.norm_add_mul_I ((1 : ℝ) / 2) (γ j)
      norm_num at this ⊢
      simpa using this
    rw [hs]
    exact Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < B := by
    have hs : B = Real.sqrt (((1 : ℝ) / 2) ^ 2 + (γ k) ^ 2) := by
      dsimp [B]
      have := Complex.norm_add_mul_I ((1 : ℝ) / 2) (γ k)
      norm_num at this ⊢
      simpa using this
    rw [hs]
    exact Real.sqrt_pos.mpr (by positivity)
  have hγj : |γ j| ≤ A := by
    dsimp [A]
    have h := Complex.abs_im_le_norm ((1 : ℂ) / 2 + (γ j : ℂ) * Complex.I)
    simpa using h
  have hγk : |γ k| ≤ B := by
    dsimp [B]
    have h := Complex.abs_im_le_norm ((1 : ℂ) / 2 + (γ k : ℂ) * Complex.I)
    simpa using h
  have hγ : |γ k - γ j| ≤ A + B := by
    calc
      |γ k - γ j| ≤ |γ k| + |γ j| := abs_sub _ _
      _ ≤ B + A := add_le_add hγk hγj
      _ = A + B := add_comm _ _
  have hsimp :
      ‖star ((1 : ℂ) / 2 + (γ j : ℂ) * Complex.I)⁻¹ *
        (((1 : ℂ) / 2 + (γ k : ℂ) * Complex.I)⁻¹)‖ = A⁻¹ * B⁻¹ := by
    rw [norm_mul, norm_star, norm_inv, norm_inv]
  rw [hsimp]
  calc
    |γ k - γ j| * (A⁻¹ * B⁻¹) = |γ k - γ j| * (A * B)⁻¹ := by
      rw [mul_inv_rev]
      ring
    _ ≤ (A + B) * (A * B)⁻¹ := by
      exact mul_le_mul_of_nonneg_right hγ (inv_nonneg.mpr (mul_pos hA hB).le)
    _ = A⁻¹ + B⁻¹ := by
      field_simp [hA.ne', hB.ne']
      ring
    _ = ‖((1 : ℂ) / 2 + (γ j : ℂ) * Complex.I)⁻¹‖ +
          ‖((1 : ℂ) / 2 + (γ k : ℂ) * Complex.I)⁻¹‖ := by
      simp [A, B, norm_inv]
