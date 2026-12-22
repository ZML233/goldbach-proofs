import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.Ring


theorem Conjectures.Goldbach.FerrNextPacketAdjointShift : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    ∀ (b : DirichletCharacter ℂ N → ℕ → ℂ),
    let C := fun (η : DirichletCharacter ℂ N) (j k : ℕ) => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (b χ j) * b (χ*η) k
    ∀ (η : DirichletCharacter ℂ N) (j k : ℕ),
    star (C η j k) = η (-1) * C (η⁻¹) k j) := by
  classical
  intro N _ _ _ b C η j k
  let f := fun χ : DirichletCharacter ℂ N => χ (-1) * star (b χ k) * b (χ*η⁻¹) j
  have e : ∑ χ, f (χ*η) = C (η⁻¹) k j := Equiv.sum_comp (Equiv.mulRight η) f
  rw [← e,Finset.mul_sum]
  unfold C
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro χ _
  have hc : star (χ (-1)) = χ (-1) := by
    rw [MulChar.star_apply',MulChar.inv_apply]
    have h : (-1 : ZMod N) = ((-1 : (ZMod N)ˣ) : ZMod N) := rfl
    rw [h,Ring.inverse_unit]
    simp
  have he : η (-1) * η (-1) = 1 := by rw [← map_mul];simp
  simp only [f, star_mul',star_star,hc,MulChar.mul_apply,mul_inv_cancel_right]
  calc
    _ = χ (-1) * b χ j * star (b (χ*η) k) * (η (-1) * η (-1)) := by rw [he];ring
    _ = _ := by ring
