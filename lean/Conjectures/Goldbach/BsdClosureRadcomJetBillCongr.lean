import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomJetBillCongr : (by classical exact ∀ {ι : Type*} [Fintype ι] {b : ι → ℝ} {I : Set ι}, (∀ i, b i ≠ 0 → i ∈ I) → ∀ {y z : ι → ℝ}, Set.EqOn y z I → ∑ i, b i * y i = ∑ i, b i * z i) := by
  intro ι _ b I hb y z hyz
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : b i = 0
  · simp [h]
  · have h1 : y i = z i := hyz (hb i h)
    simp [h1]
