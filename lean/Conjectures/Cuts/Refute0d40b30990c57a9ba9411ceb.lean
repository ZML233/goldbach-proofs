import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Refute0d40b30990c57a9ba9411ceb : ¬ (by
  classical
  exact
    let sc3 (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := ![![a, -c, -b], ![b, a, -c], ![c, b, a]]
    (∀ a b c : ℤ, (sc3 a b c).det = (a - b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b + b * c - a * c)) ∧
    (∀ a b c : ℤ, ((sc3 a b c).det).natAbs.Prime → (a - b + c).natAbs ≤ 2) ∧
    (∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ,
      ((sc3 a₁ b₁ c₁).det).natAbs.Prime → ((sc3 a₂ b₂ c₂).det).natAbs.Prime →
      ((a₁ + a₂) - (b₁ + b₂) + (c₁ + c₂)).natAbs ≤ 4)) := by
  intro h
  have bad := h.1 1 1 1
  have e := (Matrix.det_fin_three _).symm.trans bad
  exact (by decide : ¬ ((4 : ℤ) = 2)) e
