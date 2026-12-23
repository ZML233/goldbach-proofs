import Mathlib

theorem Conjectures.Goldbach.BsdClosureExportTower : (by classical exact ∀ (x : Quaternion ℝ), (∃ a b : ℤ, (a : Quaternion ℝ) + (b : Quaternion ℝ) * (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = x) ↔ (∃ a : ℤ, (a : ℝ) = x.re) ∧ (∃ b : ℤ, (b : ℝ) = x.imI) ∧ x.imJ = 0 ∧ x.imK = 0) := by
  intro x
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,by simp⟩,⟨b,by simp⟩,by simp,by simp⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,hj,hk⟩
    refine ⟨a,b,?_⟩
    ext <;> simp [ha,hb,hj,hk]
