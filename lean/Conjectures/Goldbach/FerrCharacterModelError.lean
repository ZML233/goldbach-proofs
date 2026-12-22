import Mathlib

theorem Conjectures.Goldbach.FerrCharacterModelError : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, if (a : ZMod N).val.Prime then (Real.log ((a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N) else 0
    let T := fun (G : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) * G (χ*η)
    ∀ (G : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N),
    ‖T F η - T G η‖ ≤ ∑ χ : DirichletCharacter ℂ N,
      (‖F χ - G χ‖ * ‖F (χ*η)‖ + ‖G χ‖ * ‖F (χ*η) - G (χ*η)‖)) := by
  classical
  intro N inst h he F T G η
  unfold T
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro χ _
  have ha : ‖χ (-1)‖ = 1 := by
    have hh : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have hh' := congrArg norm hh
    rw [norm_mul,norm_one] at hh'
    nlinarith [norm_nonneg (χ (-1))]
  rw [show χ (-1) * star (F χ) * F (χ*η) - χ (-1) * star (G χ) * G (χ*η) =
    χ (-1) * star (F χ - G χ) * F (χ*η) +
    χ (-1) * star (G χ) * (F (χ*η) - G (χ*η)) by rw [star_sub]; ring]
  exact (norm_add_le _ _).trans (by simp only [norm_mul,ha,norm_star,one_mul,le_refl])
