import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomQspaceHSelf : (
by classical exact ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Module (Quaternion ℝ) V] [IsScalarTower ℝ (Quaternion ℝ) V] (H : V → V → Quaternion ℝ), (∀ x y : V, star (H x y) = H y x) → (∀ x y z : V, H (x + y) z = H x z + H y z) → (∀ (q : Quaternion ℝ) (x y : V), H (q • x) y = q * H x y) → (∀ x y : V, (H x y).re = inner ℝ x y) → ∀ x : V, H x x = ((‖x‖ ^ 2 : ℝ) : Quaternion ℝ)) := by
  intro V _ _ _ _ H hs hadd hsmul hre x
  have hself : star (H x x) = H x x := hs x x
  have hi : (H x x).imI = 0 := by
    have h1 := congrArg (fun q : Quaternion ℝ => q.imI) hself
    simp at h1
    linarith
  have hj : (H x x).imJ = 0 := by
    have h1 := congrArg (fun q : Quaternion ℝ => q.imJ) hself
    simp at h1
    linarith
  have hk : (H x x).imK = 0 := by
    have h1 := congrArg (fun q : Quaternion ℝ => q.imK) hself
    simp at h1
    linarith
  have hreal : H x x = ((H x x).re : Quaternion ℝ) := by
    ext <;> simp [hi, hj, hk]
  rw [hreal, hre x x]
  simp
