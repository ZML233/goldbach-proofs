import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Ring


theorem Conjectures.Goldbach.FerrNextPacketOddTranslate : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ (ω η : DirichletCharacter ℂ N) (j k : ℕ), ω (-1) = -1 →
    2 * C η j k = ∑ χ : DirichletCharacter ℂ N, χ (-1) *
      (star (b χ j - b (χ*ω) j) * b (χ*η) k + star (b (χ*ω) j) * (b (χ*η) k - b (χ*ω*η) k))) := by
  classical
  intro N _ _ _ b C ω η j k ho
  let f := fun χ : DirichletCharacter ℂ N => χ (-1) * star (b χ j) * b (χ*η) k
  have e : ∑ χ, f (χ*ω) = C η j k := Equiv.sum_comp (Equiv.mulRight ω) f
  rw [two_mul]
  conv_lhs => rhs;rw [← e]
  unfold C
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [f,MulChar.mul_apply,ho,star_sub]
  ring
