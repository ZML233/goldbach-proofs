import Mathlib

theorem Conjectures.Goldbach.FerrNextPacketAutocorrelationEnergy : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ j k : ℕ,
    let A := fun (γ : DirichletCharacter ℂ N) (l : ℕ) => ∑ χ : DirichletCharacter ℂ N, star (b χ l) * b (χ*γ) l
    (∑ η : DirichletCharacter ℂ N, star (C η j k) * C η j k) =
      ∑ γ : DirichletCharacter ℂ N, γ (-1) * A γ j * star (A γ k)) := by
  classical
  intro N _ _ _ b C j k A
  have hstar_neg1 : ∀ χ : DirichletCharacter ℂ N, star (χ (-1)) = χ (-1) := by
    intro χ
    have hsq : χ (-1) * χ (-1) = 1 := by
      rw [← map_mul]
      simp
    have h1 : ‖χ (-1)‖ = 1 := χ.norm_neg_one
    have hne : χ (-1) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hconj : star (χ (-1)) * χ (-1) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', h1]
      norm_num
    exact mul_right_cancel₀ hne (hconj.trans hsq.symm)
  have h1 : (∑ η : DirichletCharacter ℂ N, star (C η j k) * C η j k) =
      ∑ χ₂ : DirichletCharacter ℂ N, ∑ χ₁ : DirichletCharacter ℂ N, ∑ η : DirichletCharacter ℂ N,
        (χ₁ (-1) * χ₂ (-1)) * (star (b χ₂ j) * b χ₁ j) * (star (b (χ₁ * η) k) * b (χ₂ * η) k) := by
    have hexp : ∀ η : DirichletCharacter ℂ N,
        star (C η j k) * C η j k =
        ∑ χ₁ : DirichletCharacter ℂ N, ∑ χ₂ : DirichletCharacter ℂ N,
          (χ₁ (-1) * χ₂ (-1)) * (star (b χ₂ j) * b χ₁ j) * (star (b (χ₁ * η) k) * b (χ₂ * η) k) := by
      intro η
      dsimp only [C]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ₂ _ => ?_
      simp only [star_mul', star_star, hstar_neg1]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext χ₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [h1]
  have h2 : (∑ χ₂ : DirichletCharacter ℂ N, ∑ χ₁ : DirichletCharacter ℂ N, ∑ η : DirichletCharacter ℂ N,
        (χ₁ (-1) * χ₂ (-1)) * (star (b χ₂ j) * b χ₁ j) * (star (b (χ₁ * η) k) * b (χ₂ * η) k)) =
      ∑ χ₂ : DirichletCharacter ℂ N, ∑ γ : DirichletCharacter ℂ N, ∑ ψ : DirichletCharacter ℂ N,
        γ (-1) * (star (b χ₂ j) * b (χ₂ * γ) j) * (star (b (ψ * γ) k) * b ψ k) := by
    refine Finset.sum_congr rfl fun χ₂ _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft χ₂).symm _ _ fun χ₁ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft χ₂) _ _ fun η => ?_
    have hγ : χ₂ * ((Equiv.mulLeft χ₂).symm χ₁) = χ₁ := by simp
    have hψ : ((Equiv.mulLeft χ₂) η) * ((Equiv.mulLeft χ₂).symm χ₁) = χ₁ * η := by
      change (χ₂ * η) * (χ₂⁻¹ * χ₁) = χ₁ * η
      calc
        (χ₂ * η) * (χ₂⁻¹ * χ₁) = (χ₂ * χ₂⁻¹) * (χ₁ * η) := by ac_rfl
        _ = χ₁ * η := by rw [mul_inv_cancel, one_mul]
    have hneg : ((Equiv.mulLeft χ₂).symm χ₁) (-1) = χ₁ (-1) * χ₂ (-1) := by
      have hsq : χ₂ (-1) * χ₂ (-1) = 1 := by
        rw [← map_mul]; simp
      have hmul : χ₁ (-1) = χ₂ (-1) * ((Equiv.mulLeft χ₂).symm χ₁) (-1) := by
        calc
          χ₁ (-1) = (χ₂ * ((Equiv.mulLeft χ₂).symm χ₁)) (-1) := by rw [hγ]
          _ = χ₂ (-1) * ((Equiv.mulLeft χ₂).symm χ₁) (-1) := rfl
      calc
        ((Equiv.mulLeft χ₂).symm χ₁) (-1) =
            (χ₂ (-1) * χ₂ (-1)) * ((Equiv.mulLeft χ₂).symm χ₁) (-1) := by rw [hsq, one_mul]
        _ = (χ₂ (-1) * ((Equiv.mulLeft χ₂).symm χ₁) (-1)) * χ₂ (-1) := by ring
        _ = χ₁ (-1) * χ₂ (-1) := by rw [← hmul]
    rw [hγ, hψ, hneg]
    rfl
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  dsimp only [A]
  rw [star_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ₂ _ => Finset.sum_congr rfl fun ψ _ => ?_
  simp only [star_mul', star_star]
  ring
