import Mathlib

theorem Conjectures.Goldbach.BsdClosureEcOnMap : (by classical exact ∀ {F K : Type*} [Field F] [Field K] {a b : ℤ} {x y : F} (j : F →+* K), y ^ 2 = x ^ 3 + (a : F) * x + (b : F) → (j y) ^ 2 = (j x) ^ 3 + (a : K) * (j x) + (b : K)) := by
  intro F K _ _ a b x y j hy
  have h := congrArg j hy
  simpa [map_pow, map_mul, map_add] using h
