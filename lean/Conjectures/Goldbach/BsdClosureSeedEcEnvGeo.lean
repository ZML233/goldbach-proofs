import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedEcEnvGeo : (by classical exact ∀ {F : Type*} [Field F] [CharZero F] {a b : ℤ}, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) ≠ 0) := by
  intro F _ _ a b h
  exact Int.cast_ne_zero.mpr (mul_ne_zero (by decide) h)
