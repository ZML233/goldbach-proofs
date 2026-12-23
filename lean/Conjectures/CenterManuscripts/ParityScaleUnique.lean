import Mathlib

theorem Conjectures.CenterManuscripts.ParityScaleUnique : (by
  classical
  exact ∀ r t : ℝ, 0 < r → 0 < t → Real.rpow r ((1+t)/2) = Real.rpow r ((1-t)/2) → r = 1) := by
  intro r t hr ht eq
  have h : ((1+t)/2) * Real.log r = ((1-t)/2) * Real.log r :=
    (Real.log_rpow hr ((1+t)/2)).symm.trans
      ((congrArg Real.log eq).trans (Real.log_rpow hr ((1-t)/2)))
  have hzero : t * Real.log r = 0 := by linear_combination h
  have hlog := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt ht)
  calc
    r = Real.exp (Real.log r) := (Real.exp_log hr).symm
    _ = 1 := by rw [hlog, Real.exp_zero]
