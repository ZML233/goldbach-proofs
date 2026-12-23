import Mathlib

theorem Conjectures.Goldbach.BsdClosureEcSlopeUnique : (by classical exact ∀ {F : Type*} [Field F] {a b : ℤ} {x y u v m n : F}, y ^ 2 = x ^ 3 + a * x + b → ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) ≠ 0 → m * (x - u) = y - v → m * (y + v) = x ^ 2 + x * u + u ^ 2 + a → n * (x - u) = y - v → n * (y + v) = x ^ 2 + x * u + u ^ 2 + a → m = n) := by
  classical
  intro F _ a b x y u v m n hxy hs h1 h2 h1' h2'
  have hnv : x ≠ u ∨ y + v ≠ 0 := by
    have hsmooth : 3 * x ^ 2 + (a : F) ≠ 0 ∨ 2 * y ≠ 0 := by
      by_contra! hh
      apply hs
      have hexp : ((-16 * (4 * (a : F) ^ 3 + 27 * (b : F) ^ 2)) : F) =
          (3 * x ^ 2 + (a : F)) ^ 2 * (16 * ((3 * x) ^ 2 - 4 * (3 * x ^ 2 + (a : F)))) +
            (2 * y) ^ 2 * (4 * (-4 * (3 * x) ^ 3 - 27 * y ^ 2 + 18 * (3 * x) * (3 * x ^ 2 + (a : F)))) := by
        rw [show (2 * y) ^ 2 = 4 * y ^ 2 by ring, hxy]
        ring
      rw [show ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) = -16 * (4 * (a : F) ^ 3 + 27 * (b : F) ^ 2) by push_cast; ring, hexp, hh.1, hh.2]
      ring
    by_contra! hh
    rcases hh with ⟨rfl, e⟩
    have yv : y = v := sub_eq_zero.mp (by rw [← h1]; ring)
    rcases hsmooth with hz | hz
    · apply hz
      linear_combination -h2 + m * e
    · exact hz (by linear_combination yv + e)
  rcases hnv with ne | ne
  · exact mul_right_cancel₀ (sub_ne_zero.mpr ne) (h1.trans h1'.symm)
  · exact mul_right_cancel₀ ne (h2.trans h2'.symm)
