import Mathlib

theorem Conjectures.Goldbach.BsdClosureExportTowerBridge : (by classical exact ∀ (K : Subring (Quaternion ℝ)) (D : Submonoid ℕ) (x : Quaternion ℝ), x ∈ K → ∃ n ∈ D, n • x ∈ K) := by
  classical
  intro K D x hx
  exact ⟨1, D.one_mem, by simpa using hx⟩
