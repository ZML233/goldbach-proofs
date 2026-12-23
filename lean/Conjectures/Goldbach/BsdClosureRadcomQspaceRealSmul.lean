import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomQspaceRealSmul : (by classical exact ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Module (Quaternion ℝ) V] [IsScalarTower ℝ (Quaternion ℝ) V] (r : ℝ) (x : V), (r : Quaternion ℝ) • x = r • x) := by
  intro V _ _ _ _ r x
  have hr : (r : Quaternion ℝ) = r • (1 : Quaternion ℝ) := by
    ext <;> simp
  rw [hr, smul_assoc, one_smul]
