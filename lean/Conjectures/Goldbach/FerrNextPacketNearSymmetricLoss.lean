import Mathlib

theorem Conjectures.Goldbach.FerrNextPacketNearSymmetricLoss : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ (η : DirichletCharacter ℂ N) (S : Finset ℕ) (γ : ℕ → ℝ) (a : ℕ → ℂ),
    let D := fun j k => star (a j) * a k * C η j k
    let E := fun (j k : ℕ) (t : ℝ) => Complex.exp ((((γ k - γ j) * t : ℝ) : ℂ) * Complex.I)
    ∀ h δ : ℝ, 0 ≤ δ →
    let P := (S ×ˢ S).filter (fun p => |γ p.2 - γ p.1| ≤ δ)
    ‖∑ p ∈ P, D p.1 p.2 * ((E p.1 p.2 h + E p.1 p.2 (-h)) / 2 - 1)‖ ≤
      (δ * h)^2 / 2 * ∑ p ∈ P, ‖D p.1 p.2‖) := by
  classical
  intro N _ _ _ b C η S γ a D E h δ hδ P
  have hcos : ∀ x : ℝ, (Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (((-x : ℝ) : ℂ) * Complex.I)) / 2 =
      (Real.cos x : ℂ) := by
    intro x
    rw [Complex.ofReal_cos, Complex.cos]
    simp [mul_comm]
  have hterm : ∀ p ∈ P,
      ‖D p.1 p.2 * ((E p.1 p.2 h + E p.1 p.2 (-h)) / 2 - 1)‖ ≤ (δ * h) ^ 2 / 2 * ‖D p.1 p.2‖ := by
    intro p hp
    have hdiff : |γ p.2 - γ p.1| ≤ δ := (Finset.mem_filter.mp hp).2
    set x := (γ p.2 - γ p.1) * h
    have hE : (E p.1 p.2 h + E p.1 p.2 (-h)) / 2 - 1 = ((Real.cos x - 1 : ℝ) : ℂ) := by
      dsimp only [E]
      have hneg : (γ p.2 - γ p.1) * (-h) = -x := by dsimp only [x]; ring
      rw [hneg, hcos x]
      push_cast
      rfl
    rw [hE, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |Real.cos x - 1| ≤ (δ * h) ^ 2 / 2 := by
      have h1 : Real.cos x - 1 = -(2 * Real.sin (x / 2) ^ 2) := by
        have h2 := Real.cos_two_mul (x / 2)
        have h3 := Real.sin_sq_add_cos_sq (x / 2)
        have h4 : 2 * (x / 2) = x := by ring
        rw [h4] at h2
        linarith
      rw [h1, abs_neg, abs_of_nonneg (by positivity)]
      have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
      have hsin_sq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have hx_le : |x| ≤ |δ * h| := by
        dsimp only [x]
        rw [abs_mul, abs_mul, abs_of_nonneg hδ]
        exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg h)
      have hx_sq : x ^ 2 ≤ (δ * h) ^ 2 := by
        rw [← sq_abs x, ← sq_abs (δ * h)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx_le 2
      linarith
    have hDnn : 0 ≤ ‖D p.1 p.2‖ := norm_nonneg _
    calc
      ‖D p.1 p.2‖ * |Real.cos x - 1| ≤ ‖D p.1 p.2‖ * ((δ * h) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left habs hDnn
      _ = (δ * h) ^ 2 / 2 * ‖D p.1 p.2‖ := by ring
  calc
    ‖∑ p ∈ P, D p.1 p.2 * ((E p.1 p.2 h + E p.1 p.2 (-h)) / 2 - 1)‖
      ≤ ∑ p ∈ P, ‖D p.1 p.2 * ((E p.1 p.2 h + E p.1 p.2 (-h)) / 2 - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ P, (δ * h) ^ 2 / 2 * ‖D p.1 p.2‖ := Finset.sum_le_sum hterm
    _ = (δ * h) ^ 2 / 2 * ∑ p ∈ P, ‖D p.1 p.2‖ := (Finset.mul_sum ..).symm
