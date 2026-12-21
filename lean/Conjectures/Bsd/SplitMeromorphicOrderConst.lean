import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderConst : (by classical exact ∀ (z : ℂ) (e : ℂ), e ≠ 0 → meromorphicOrderAt (fun _ : ℂ => e) z = 0) := by
  intro z e he
  simp [meromorphicOrderAt_const, he]
