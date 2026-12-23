import Mathlib

theorem Conjectures.CenterManuscripts.FibreSubstitution : (by
  classical
  exact ∀ (f : ℚ → ℚ → ℚ) (x c h : ℚ), f x c ≠ 0 ∨ h ≠ 0 → ((∃ t : ℚ, f x (c + h * t) = 0) ↔ h ≠ 0 ∧ ∃ y : ℚ, f x y = 0)) := by
  classical
  intro f x c h hcond
  constructor
  · rintro ⟨t, ht⟩
    have hh : h ≠ 0 := by
      intro h0
      subst h0
      have : f x c = 0 := by simpa using ht
      exact hcond.elim (fun hc => hc this) (fun hne => hne rfl)
    exact ⟨hh, c + h * t, ht⟩
  · rintro ⟨hh, y, hy⟩
    refine ⟨(y - c) / h, ?_⟩
    have hcalc : c + h * ((y - c) / h) = y := by
      field_simp [hh]
      ring
    rw [hcalc]
    exact hy
