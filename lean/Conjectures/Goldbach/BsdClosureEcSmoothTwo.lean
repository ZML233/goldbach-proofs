import Mathlib

theorem Conjectures.Goldbach.BsdClosureEcSmoothTwo : (by classical exact ∀ {F : Type*} [Field F] {a b : ℤ}, ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) ≠ 0 → (2 : F) ≠ 0) := by
  intro F _ a b hD h2
  apply hD
  have h16 : (16 : F) = 0 := by
    calc (16 : F) = (2 : F) ^ 4 := by norm_num
      _ = 0 := by rw [h2]; ring
  push_cast
  rw [show (-16 : F) = -(16 : F) by norm_num, h16, neg_zero, zero_mul]
