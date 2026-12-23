import Mathlib

theorem Conjectures.Bsd.ClosureSeedEc01 : (by
  classical
  exact ∀ (a b : ℤ), (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2)) := by
  intro a b
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring
