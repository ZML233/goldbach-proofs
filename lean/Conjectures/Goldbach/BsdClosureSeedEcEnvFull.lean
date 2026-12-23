import Mathlib

theorem Conjectures.Goldbach.BsdClosureSeedEcEnvFull : (by classical exact ∀ {F : Type*} [Field F] {a b : ℤ} {x y : F}, y ^ 2 = x ^ 3 + a * x + b → ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) ≠ 0 → 3 * x ^ 2 + a ≠ 0 ∨ 2 * y ≠ 0) := by
  intro F _ a b x y h hdisc
  by_contra hc
  simp only [not_or, not_ne_iff] at hc
  rcases hc with ⟨h1, h2⟩
  apply hdisc
  push_cast
  rcases mul_eq_zero.mp h2 with h2z | hy0
  · rw [show (-16 : F) = -8 * 2 by ring, h2z]
    ring
  · have ha : (a : F) = -3 * x ^ 2 := by linear_combination h1
    have hb : (b : F) = 2 * x ^ 3 := by
      rw [hy0, ha] at h
      linear_combination -h
    rw [ha, hb]
    ring
