import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.CenterManuscripts.ParityCancelPower : (by
  classical
  exact ∀ (t a b w : ℂ) (m : ℕ), t ≠ 0 → (-t)^m*a = w*(t^m*b) → (-1:ℂ)^m*a=w*b) := by
  intro t a b w m ht h
  apply mul_left_cancel₀ (pow_ne_zero m ht)
  calc
    _ = (-t)^m * a := by rw [neg_eq_neg_one_mul t, mul_pow]; ring
    _ = _ := h
    _ = _ := by ring
