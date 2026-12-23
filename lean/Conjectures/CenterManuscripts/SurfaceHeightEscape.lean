import Mathlib

theorem Conjectures.CenterManuscripts.SurfaceHeightEscape : (by
  classical
  exact ∀ x y z b M : ℝ, 1 ≤ b → M < y → 0 ≤ M → x ≤ 2*y → (4*b+2)*y-M ≤ z+b*x → (2*b+1)*y < z) := by
  intro x y z b M hb hMy _ hx hrec
  have hbx := mul_le_mul_of_nonneg_left hx (show 0 ≤ b by linarith only [hb])
  nlinarith only [hrec, hMy, hbx]
