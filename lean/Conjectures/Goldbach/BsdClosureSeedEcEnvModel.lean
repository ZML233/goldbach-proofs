import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedEcEnvModel : (by classical exact ∀ {F : Type*} [Field F] (a b : ℤ), ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) = -16 * (4 * (a : F) ^ 3 + 27 * (b : F) ^ 2)) := by
  intro F _ a b
  push_cast
  ring
