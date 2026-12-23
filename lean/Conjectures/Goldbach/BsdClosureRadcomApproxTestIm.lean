import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomApproxTestIm : (by classical exact ∀ {R : Type*} [Ring R] {g p q x : R}, p * g = q * g → x ∈ Set.range (fun z => g * z) → p * x = q * x) := by
  intro R _ g p q x hpg hx
  rcases hx with ⟨z, rfl⟩
  calc p * (g * z) = (p * g) * z := by simp [mul_assoc]
    _ = (q * g) * z := by rw [hpg]
    _ = q * (g * z) := by simp [mul_assoc]
