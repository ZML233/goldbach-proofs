import Mathlib

theorem Conjectures.Goldbach.BsdClosureEcOnDiscriminantExpansion : (by classical exact ∀ {F : Type*} [Field F] {a b : ℤ} {x y : F}, y ^ 2 = x ^ 3 + a * x + b → let d := 3 * x ^ 2 + a; ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) = d ^ 2 * (16 * ((3 * x) ^ 2 - 4 * d)) + (2 * y) ^ 2 * (4 * (-4 * (3 * x) ^ 3 - 27 * y ^ 2 + 18 * (3 * x) * d))) := by
  intro F _ a b x y hy
  dsimp only
  push_cast
  have hy' : y ^ 2 = x ^ 3 + (a : F) * x + (b : F) := hy
  linear_combination (432 * (y^2 + (x^3 + (a:F)*x + (b:F)) - 2*x^3 - 2*(a:F)*x)) * hy'
