import Mathlib

theorem Conjectures.CenterManuscripts.QuadEdgeSquares : (by
  classical
  exact ∀ A B C D n b j l : ℤ, A*C=j^2 → A*D+C*B+n=2*j*l → B*D+b=l^2 → A*(b*A-n*B)=(A*l-B*j)^2 ∧ C*(b*C-n*D)=(C*l-D*j)^2) := by
  intro A B C D n b j l h₂ h₁ h₀
  constructor
  · linear_combination A^2 * h₀ - A*B * h₁ + B^2 * h₂
  · linear_combination C^2 * h₀ - C*D * h₁ + D^2 * h₂
