import Mathlib

theorem Conjectures.CenterManuscripts.TunnellOddExclusion : (by
  classical
  exact ∀ x y z u : ℤ, 8 ∣ u → (x^2+2*y^2+u*z^2) % 8 ≠ 5 ∧ (x^2+2*y^2+u*z^2) % 8 ≠ 7) := by
  intro x y z u hu
  have h : x^2+2*y^2+u*z^2 ≡ (x % 8)^2+2*(y % 8)^2 [ZMOD 8] := by
    simpa only [zero_mul, add_zero] using
      ((((Int.mod_modEq x 8).symm.pow 2).add (((Int.mod_modEq y 8).symm.pow 2).mul_left 2)).add
        (hu.modEq_zero_int.mul_right (z^2)))
  change (x^2+2*y^2+u*z^2) % 8 = _ at h
  rw [h]
  have tab (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 7) (hb : 0 ≤ b) (hb' : b ≤ 7) :
      (a^2+2*b^2) % 8 ≠ 5 ∧ (a^2+2*b^2) % 8 ≠ 7 := by
    interval_cases a <;> interval_cases b <;> decide
  apply tab <;> omega
