import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomJetMidMem : (by classical exact ∀ {a : ℝ}, 0 < a → ∀ {n : ℕ} (j : Fin n), a * ((j.val : ℝ) + 1 / 2) / n ∈ Set.Ioo 0 a) := by
  intro a ha n j
  have hn : 0 < n := j.pos
  constructor
  · apply div_pos _ (by exact_mod_cast hn)
    apply mul_pos ha
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    positivity
  · rw [div_lt_iff₀ (by exact_mod_cast hn)]
    have hlt : (j.val : ℝ) + 1 / 2 < (n : ℝ) := by
      have h1 : (j.val : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt j.isLt
      linarith
    nlinarith
