import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem Conjectures.TwinPrimes.Fqkl3LowGcdCornerGap : (by
  classical
  exact ∀ (m₀ : ℕ), 1 ≤ m₀ →
    let n : ℝ := (11 * m₀ : ℝ)
    let u : ℝ := 4 / 11
    let v : ℝ := 5 / 11
    let z : ℝ := 3 / 11
    let δ₀ : ℝ := 0
    let r₀ : ℕ := (m₀ + 1) / 2
    let directExp : ℝ := 18 * (m₀ : ℝ)
    let targetExp : ℝ := (35 / 2) * (m₀ : ℝ)
    1 / 3 ≤ u ∧ u ≤ v ∧ v ≤ 4 * u - 1 ∧ 12 < 5 * u + 23 * v ∧
      (u + v) / 3 ≤ z ∧ z ≤ (1 - v) / 2 ∧ δ₀ ≤ z - (u + v) / 3 ∧
      ((m₀ : ℝ) / 2 ≤ (r₀ : ℝ)) ∧
      ((r₀ : ℝ) ≤ (m₀ : ℝ) / 2 + 1 / 2) ∧
      directExp - targetExp = (m₀ : ℝ) / 2 ∧
      0 < 2 * n * ((1 - v) - (u + v) / 3)) := by
  intro m hm
  have h₁ : m ≤ 2 * ((m+1)/2) := by omega
  have h₂ : 2 * ((m+1)/2) ≤ m + 1 := by omega
  have a : (m : ℝ) ≤ 2 * (((m+1)/2 : ℕ) : ℝ) := by exact_mod_cast h₁
  have b : 2 * (((m+1)/2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h₂
  have c : (1 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (solve | norm_num) | linarith
