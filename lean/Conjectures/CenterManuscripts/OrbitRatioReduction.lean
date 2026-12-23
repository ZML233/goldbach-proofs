import Mathlib

theorem Conjectures.CenterManuscripts.OrbitRatioReduction : (by
  classical
  exact ∀ (u μ a P Q : ℂ) (n m : ℕ), μ ≠ 0 → u^n = a*μ^m → (u^n*P = μ^m*Q ↔ a*P = Q)) := by
  classical
  intro u μ a P Q n m hμ h
  have hm : μ^m ≠ 0 := pow_ne_zero m hμ
  constructor
  · intro h1
    rw [h] at h1
    apply mul_left_cancel₀ hm
    calc μ^m * (a * P) = (a * μ^m) * P := by ring
      _ = μ^m * Q := h1
  · intro h1
    rw [h]
    calc (a * μ^m) * P = μ^m * (a * P) := by ring
      _ = μ^m * Q := by rw [h1]
