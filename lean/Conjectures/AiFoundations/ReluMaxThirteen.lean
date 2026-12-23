import Mathlib
import Conjectures.AiFoundations.ReluMaxAllArities

theorem Conjectures.AiFoundations.ReluMaxThirteen : (by
  classical
  exact
    let n := 13
    ∃ p q : ℕ, ∃ W : Fin p → Fin n → ℝ, ∃ U : Fin q → Fin p → ℝ, ∃ v : Fin q → ℝ,
    ∃ a : Fin p → ℝ, ∃ b : Fin q → ℝ, ∃ c : ℝ,
    ∀ x : Fin n → ℝ, ∃ i : Fin n, (∀ j, x j ≤ x i) ∧
    (∑ j : Fin q, v j * max 0 ((∑ k : Fin p, U j k * max 0 ((∑ l : Fin n, W k l * x l) + a k)) + b j)) + c = x i) := by
  exact Conjectures.AiFoundations.ReluMaxAllArities 13 (by norm_num)
