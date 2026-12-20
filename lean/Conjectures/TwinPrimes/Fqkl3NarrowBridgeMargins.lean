import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.TwinPrimes.Fqkl3NarrowBridgeMargins : (by
  classical
  exact (∀ u v z δ₀ : ℝ,
      1 / 3 ≤ u → u ≤ v → v ≤ 4 * u - 1 → 12 < 5 * u + 23 * v →
      (u + v) / 3 ≤ z → z ≤ (1 - v) / 2 → 0 ≤ δ₀ → δ₀ ≤ z - (u + v) / 3 →
      3 * (1 - v) + z - 2 + 2 * δ₀ < 0 ∧
      2 * (1 - v) - 1 - z / 2 + δ₀ < 0 ∧
      (2 * δ₀ + (2 * (1 - v) - 1 - z / 2 + δ₀) < 0 ↔
        3 * δ₀ < 2 * v - 1 + z / 2)) ∧
    let u : ℝ := 37 / 100
    let v : ℝ := 9 / 20
    let z : ℝ := 137 / 500
    let δ₀ : ℝ := 1 / 3000
    (12 < 5 * u + 23 * v ∧ v ≤ 4 * u - 1 ∧ u ≤ v ∧
      (u + v) / 3 ≤ z ∧ z ≤ (1 - v) / 2 ∧ δ₀ ≤ z - (u + v) / 3 ∧
      (2 * v - 1 + z / 2) - 3 * δ₀ = 9 / 250)) := by
  dsimp only
  constructor
  · intro u v z δ₀ hu huv hv hbig hz hzup hδ0 hδ
    refine ⟨?_, ?_, ?_⟩
    · linarith [hv, hbig, hzup, hδ]
    · linarith [hv, hbig, hzup, hδ]
    · constructor <;> intro h <;> linarith
  · norm_num
