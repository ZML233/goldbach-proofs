import Mathlib

theorem Conjectures.Goldbach.FerrZeroPacketCross : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, if (a : ZMod N).val.Prime then (Real.log ((a : ZMod N).val : ℝ) : ℂ) * χ (a : ZMod N) else 0
    let T := fun (G : DirichletCharacter ℂ N → ℂ) (η : DirichletCharacter ℂ N) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (G χ) * G (χ*η)
    ∀ (I : Finset ℕ) (ρ : ℕ → ℂ) (b : DirichletCharacter ℂ N → ℕ → ℂ) (η : DirichletCharacter ℂ N),
    let H := fun j => Complex.exp (ρ j * (Real.log (N:ℝ) : ℂ)) / ρ j
    let G := fun χ => ∑ j ∈ I, b χ j * H j
    T G η = ∑ j ∈ I, ∑ k ∈ I, (star (H j) * H k) * ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k) := by
  classical
  intro N inst h he F T I ρ b η H G
  unfold T G
  simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro χ _
  ring
