import Mathlib

theorem Conjectures.Bsd.SplitShortJ1728Iff : (by classical exact ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] [W.IsShortNF], (W.j = 1728 ↔ W.a₆ = 0)) := by
  intro W _ _
  have h : W.j * W.Δ = W.c₄ ^ 3 := by
    rw [W.j_eq, mul_right_comm, inv_mul_cancel₀ W.isUnit_Δ.ne_zero, one_mul]
  have r := W.c_relation
  rw [W.c₆_of_isShortNF] at r
  constructor
  · intro he
    rw [he] at h
    nlinarith [sq_nonneg W.a₆]
  · intro he
    apply mul_right_cancel₀ W.isUnit_Δ.ne_zero
    rw [he] at r
    linarith
