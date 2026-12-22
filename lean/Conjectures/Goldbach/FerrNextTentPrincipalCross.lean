import Mathlib

/- Separate the principal terms in the twisted cross product. -/

section
theorem Conjectures.Goldbach.FerrNextTentPrincipalCross : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let T := fun (g : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (g χ) * g (χ * η)
    let M := fun χ : DirichletCharacter ℂ N => if χ = 1 then (N:ℂ)/4 else 0
    ∀ H : DirichletCharacter ℂ N → ℂ, ∀ η : DirichletCharacter ℂ N, η ≠ 1 → η (-1) = 1 →
    T (fun χ => M χ - H χ) η = T H η - (N:ℂ)/4 * (H η + star (H (η⁻¹)))) := by

  classical
  intro N hN _ _ T M H η hn hη
  have h1 : (1 : DirichletCharacter ℂ N) (-1) = 1 := by
    exact MulChar.one_apply (isUnit_one.neg)
  have h2 : (η⁻¹) (-1) = 1 := by
    have hh := congrArg (fun χ : DirichletCharacter ℂ N => χ (-1)) (inv_mul_cancel η)
    change (η⁻¹ * η) (-1) = (1:DirichletCharacter ℂ N) (-1) at hh
    rwa [MulChar.mul_apply,hη,mul_one,h1] at hh
  have ht (χ : DirichletCharacter ℂ N) :
      χ (-1) * star (M χ - H χ) * (M (χ*η) - H (χ*η)) =
      χ (-1) * star (H χ) * H (χ*η) -
        (if χ = 1 then (N:ℂ)/4 * H η else 0) -
        (if χ = η⁻¹ then (N:ℂ)/4 * star (H (η⁻¹)) else 0) := by
    by_cases h : χ = 1
    · subst χ
      simp [M,hn,h1,Ne.symm (inv_ne_one.mpr hn)]
      <;> ring
    by_cases hh : χ = η⁻¹
    · subst χ
      simp [M,h,h2]
      <;> ring
    have h' : χ * η ≠ 1 := fun hp => hh (eq_inv_of_mul_eq_one_left hp)
    simp [M,h,h',hh]
  unfold T
  simp_rw [ht]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  simp
  ring
end
