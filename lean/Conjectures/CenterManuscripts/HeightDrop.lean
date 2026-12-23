import Mathlib

theorem Conjectures.CenterManuscripts.HeightDrop : (by
  classical
  exact ∀ P Q R U M : ℝ, 0 ≤ U → R ≤ M → 4 * Q = 2 * P + 2 * R - U → M + 1 < P → Q + 1/2 < P) := by
  classical
  intro P Q R U M hU hRM hQ hP
  nlinarith
