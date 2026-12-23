import Mathlib

theorem Conjectures.CenterManuscripts.FieldJointParity : (by
  classical
  exact (∀ a b : ℤ, (∃ u v : ℤ, a = u+v ∧ b = u-v) ↔ a % 2 = b % 2) ∧ (∃ x : ℤ, 2*x = 2) ∧ (∃ y : ℤ, 2*y = 0) ∧ ¬ ∃ u v : ℤ, 2*(u+v) = 2 ∧ 2*(u-v) = 0) := by
  refine ⟨?_, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, ?_⟩
  · intro a b
    constructor
    · rintro ⟨u, v, rfl, rfl⟩
      omega
    · intro hab
      exact ⟨(a + b) / 2, (a - b) / 2, by omega, by omega⟩
  · rintro ⟨u, v, h1, h2⟩
    omega
