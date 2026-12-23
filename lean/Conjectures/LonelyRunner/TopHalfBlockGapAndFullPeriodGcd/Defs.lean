import Mathlib

namespace LRTop

noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

def Prim (M : ℕ) : Prop :=
  ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k, 0 < w k) →
    Finset.univ.gcd w = 1 →
    ∃ t : ℝ, 0 < t ∧ ∀ k, 1 / (M : ℝ) ≤ rho ((w k : ℝ) * t)

end LRTop
