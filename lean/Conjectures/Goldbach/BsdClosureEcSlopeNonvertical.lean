import Mathlib

-- Source: OpenAI math family 386 (BSD closure), OAI/NumberTheory/RankCircuits/EC/Curve.lean:98-106,
-- Slope.nonvertical (Apache-2.0).

theorem Conjectures.Goldbach.BsdClosureEcSlopeNonvertical : (by classical exact ∀ {F : Type*} [Field F] {a b : ℤ} {x y u v m : F}, y ^ 2 = x ^ 3 + a * x + b → ((-16 * (4 * a ^ 3 + 27 * b ^ 2) : ℤ) : F) ≠ 0 → m * (x - u) = y - v → m * (y + v) = x ^ 2 + x * u + u ^ 2 + a → x ≠ u ∨ y + v ≠ 0) := by
  intro F _ a b x y u v m hcurve hsmooth hslope hdual
  by_contra h
  push Not at h
  rcases h with ⟨hxu, hyv⟩
  subst u
  by_cases h2 : (2 : F) = 0
  · apply hsmooth
    push_cast
    have h4 : (4 : F) = 0 := by linear_combination 2 * h2
    have h16 : (16 : F) = 0 := by linear_combination 4 * h4
    rw [h16]
    ring
  · have hv : v = -y := by linear_combination hyv
    have htwoy : (2 : F) * y = 0 := by
      rw [hv] at hslope
      ring_nf at hslope ⊢
      exact hslope.symm
    have hy0 : y = 0 := by
      exact (mul_eq_zero.mp htwoy).resolve_left h2
    have h0 : (3 : F) * x ^ 2 + (a : F) = 0 := by
      rw [hyv, mul_zero] at hdual
      ring_nf at hdual ⊢
      exact hdual.symm
    have ha : (a : F) = -3 * x ^ 2 := by linear_combination h0
    have hb : (b : F) = 2 * x ^ 3 := by
      rw [hy0, ha] at hcurve
      ring_nf at hcurve ⊢
      linear_combination -hcurve
    apply hsmooth
    push_cast
    rw [ha, hb]
    ring
