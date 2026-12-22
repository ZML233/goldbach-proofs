import Mathlib

theorem Conjectures.Bsd.PortErFunctionalReflection : (by
  classical
  exact
    ∀ Λ : ℂ → ℂ, Differentiable ℂ Λ →
     (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s) →
     ((∀ s : ℂ, Λ s = 0 → s.re = 1) ↔ (∀ s : ℂ, 1 < s.re → Λ s ≠ 0))) := by
  intro L _ h
  obtain ⟨w, _, hw⟩ := h
  constructor
  · exact fun hL s hs hz => (ne_of_gt hs) (hL s hz)
  · intro hL s hzero
    apply le_antisymm
    · exact le_of_not_gt fun h => hL s h hzero
    · by_contra! ht
      apply hL (2 - s)
      · norm_num
        linarith
      · rw [hw, hzero, mul_zero]
