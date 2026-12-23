import Mathlib

theorem Conjectures.CenterManuscripts.QuadPluckerContradiction : (by
  classical
  exact ∀ x y z : ℤ, x-y+z=0 → x^2=y^2 → y^2=z^2 → x=0 ∧ y=0 ∧ z=0) := by
  intro x y z h hxy hyz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with h₁ | h₁ <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hyz with h₂ | h₂ <;> omega
