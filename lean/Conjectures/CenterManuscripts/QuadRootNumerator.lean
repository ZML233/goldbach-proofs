import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination

theorem Conjectures.CenterManuscripts.QuadRootNumerator : (by
  classical
  exact ∀ f g u v : ℤ, f ∣ 3 → f ∣ u+v → f ∣ g*(u-2*v) ∧ f ∣ g*(2*u-v)) := by
  intro f g u v h3 huv
  obtain ⟨k, hk⟩ := h3
  obtain ⟨l, hl⟩ := huv
  constructor
  · refine ⟨g * (l - k * v), ?_⟩
    linear_combination g * hl - g * v * hk
  · refine ⟨g * (2 * l - k * v), ?_⟩
    linear_combination 2 * g * hl - g * v * hk
