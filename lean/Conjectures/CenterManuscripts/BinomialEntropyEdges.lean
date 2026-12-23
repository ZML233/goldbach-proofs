import Mathlib

theorem Conjectures.CenterManuscripts.BinomialEntropyEdges : (by
  classical
  exact ∀ d : ℕ, (let F := fun x : ℝ => x^d * (-x*Real.log x-(1-x)*Real.log (1-x)); F 0=0 ∧ F 1=0 ∧ ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < F x)) := by
  intro d
  dsimp only
  refine ⟨by simp, by simp, ?_⟩
  intro x hx
  have ht : 0 < 1 - x := sub_pos.mpr hx.2
  have hs : 1 - x < 1 := sub_lt_self _ hx.1
  apply mul_pos (pow_pos hx.1 d)
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg ht (Real.log_neg ht hs)).trans
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hx.1) (Real.log_neg hx.1 hx.2)))
