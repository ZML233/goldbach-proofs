import Mathlib

theorem Conjectures.Goldbach.FerrNextPacketFarBoxcar : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ (η : DirichletCharacter ℂ N) (S : Finset ℕ) (γ : ℕ → ℝ) (a : ℕ → ℂ),
    let D := fun j k => star (a j) * a k * C η j k
    let E := fun (j k : ℕ) (t : ℝ) => Complex.exp ((((γ k - γ j) * t : ℝ) : ℂ) * Complex.I)
    ∀ (h δ ε : ℝ) (m : ℕ), 0 ≤ δ → 0 < ε →
    let P := (S ×ˢ S).filter (fun p => δ < |γ p.2 - γ p.1|)
    (∀ p ∈ P, ε ≤ ‖1 - E p.1 p.2 h‖) →
    ε * ‖∑ l ∈ Finset.range m, ∑ p ∈ P, D p.1 p.2 * E p.1 p.2 h ^ l‖ ≤
      2 * ∑ p ∈ P, ‖D p.1 p.2‖) := by
  classical
  intro N _ _ _ b C η S γ a D E h δ ε m _ hε P hlow
  rw [Finset.sum_comm]
  have hterm : ∀ p ∈ P,
      ε * ‖∑ l ∈ Finset.range m, D p.1 p.2 * E p.1 p.2 h ^ l‖ ≤ 2 * ‖D p.1 p.2‖ := by
    intro p hp
    rw [← Finset.mul_sum, norm_mul]
    set z := E p.1 p.2 h
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hlow_p : ε ≤ ‖1 - z‖ := hlow p hp
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [h1, sub_self, norm_zero] at hlow_p
      linarith
    have hgeom : (∑ l ∈ Finset.range m, z ^ l) = (z ^ m - 1) / (z - 1) := geom_sum_eq hz_ne m
    have hnum : ‖z ^ m - 1‖ ≤ 2 := by
      calc
        ‖z ^ m - 1‖ ≤ ‖z ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ ^ m + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    have hden : ε ≤ ‖z - 1‖ := by
      rwa [norm_sub_rev]
    have hden_pos : 0 < ‖z - 1‖ := lt_of_lt_of_le hε hden
    have hfrac : ε * ‖(z ^ m - 1) / (z - 1)‖ ≤ 2 := by
      rw [norm_div]
      calc
        ε * (‖z ^ m - 1‖ / ‖z - 1‖) ≤ ‖z - 1‖ * (‖z ^ m - 1‖ / ‖z - 1‖) := by
          apply mul_le_mul_of_nonneg_right hden (div_nonneg (norm_nonneg _) (le_of_lt hden_pos))
        _ = ‖z ^ m - 1‖ := mul_div_cancel₀ _ (ne_of_gt hden_pos)
        _ ≤ 2 := hnum
    rw [hgeom]
    have hDnn : 0 ≤ ‖D p.1 p.2‖ := norm_nonneg _
    calc
      ε * (‖D p.1 p.2‖ * ‖(z ^ m - 1) / (z - 1)‖) =
          ‖D p.1 p.2‖ * (ε * ‖(z ^ m - 1) / (z - 1)‖) := by ring
      _ ≤ ‖D p.1 p.2‖ * 2 := mul_le_mul_of_nonneg_left hfrac hDnn
      _ = 2 * ‖D p.1 p.2‖ := by ring
  calc
    ε * ‖∑ p ∈ P, ∑ l ∈ Finset.range m, D p.1 p.2 * E p.1 p.2 h ^ l‖
      ≤ ε * ∑ p ∈ P, ‖∑ l ∈ Finset.range m, D p.1 p.2 * E p.1 p.2 h ^ l‖ := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt hε)
    _ = ∑ p ∈ P, ε * ‖∑ l ∈ Finset.range m, D p.1 p.2 * E p.1 p.2 h ^ l‖ := Finset.mul_sum ..
    _ ≤ ∑ p ∈ P, 2 * ‖D p.1 p.2‖ := Finset.sum_le_sum hterm
    _ = 2 * ∑ p ∈ P, ‖D p.1 p.2‖ := (Finset.mul_sum ..).symm
