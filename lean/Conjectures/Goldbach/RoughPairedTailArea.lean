import Mathlib

private theorem positiveSquareDeriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0)^2) (2 * max x 0) x := by
  have sq (z : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*z) z := by
    simpa using! (hasDerivAt_id' z).pow 2
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · subst x
    rw [max_self, mul_zero]
    have hl : HasDerivWithinAt (fun y : ℝ => (max y 0)^2) 0 (Set.Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro y hy
        simp [max_eq_right (show y ≤ 0 from hy)]
      · simp
    have hr : HasDerivWithinAt (fun y : ℝ => (max y 0)^2) 0 (Set.Ici 0) 0 := by
      have H := sq 0
      rw [mul_zero] at H
      apply H.hasDerivWithinAt.congr
      · intro y hy
        rw [max_eq_left (show 0 ≤ y from hy)]
      · simp
    simpa using hl.union hr
  · rw [max_eq_left h.le]
    apply (sq x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

theorem Conjectures.Goldbach.RoughPairedTailArea : (by
  classical
  exact ∀ v : ℝ, 0 ≤ v →
    4 * (∫ t in (0:ℝ)..1, (max (1 - 4*t/5 - v) 0 - max (t/5 - v) 0)) =
      5/2 * (max (1-v) 0)^2 - 25/2 * (max (1/5-v) 0)^2) := by
  intro v hv
  let F := fun t : ℝ => (-5/8) * (max (1-4*t/5-v) 0)^2 - (5/2) * (max (t/5-v) 0)^2
  let f := fun t : ℝ => max (1-4*t/5-v) 0 - max (t/5-v) 0
  have h (t : ℝ) : HasDerivAt F (f t) t := by
    have a := (((((hasDerivAt_id' t).const_mul 4).div_const 5).const_sub 1).sub_const v)
    have b := ((hasDerivAt_id' t).div_const 5).sub_const v
    have c := ((positiveSquareDeriv _).comp t a).const_mul (-5/8)
    have d := ((positiveSquareDeriv _).comp t b).const_mul (5/2)
    unfold F f
    convert c.sub d using 1
    · rfl
    ring
  have hi : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  change 4 * (∫ t in (0:ℝ)..1, f t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) hi]
  unfold F
  norm_num [max_eq_right (show -v ≤ 0 by linarith)]
  ring
