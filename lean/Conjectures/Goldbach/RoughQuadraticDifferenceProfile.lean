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

private theorem tent (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * max (t+a+b) 0 - 2 * max (t+a-b) 0 -
      (2 * max (t-a+b) 0 - 2 * max (t-a-b) 0) =
      2 * max 0 (min (2*a) (min (2*b) (a+b - |t|))) := by
  simp only [abs_eq_max_neg, max_def, min_def]
  grind

theorem Conjectures.Goldbach.RoughQuadraticDifferenceProfile : (by
  classical
  exact ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    let Q : ℝ → ℝ := fun r => (max r 0)^2
    let U : ℝ → ℝ := fun r =>
      Q (r+a+b) - Q (r+a-b) - (Q (r-a+b) - Q (r-a-b))
    ∀ t : ℝ, 0 ≤ U t ∧ U t ≤ 8*a*b ∧
      HasDerivAt U (2 * max 0 (min (2*a) (min (2*b) (a+b - |t|)))) t) := by
  intro a b ha hb Q U t
  let D := fun x : ℝ => 2 * max 0 (min (2*a) (min (2*b) (a+b - |x|)))
  have hd : ∀ x, HasDerivAt U (D x) x := by
    intro x
    dsimp only [D]
    rw [← tent a b x ha hb]
    have h := hasDerivAt_id' x
    have hh := (((positiveSquareDeriv (x+a+b)).comp x ((h.add_const a).add_const b)).sub
      ((positiveSquareDeriv (x+a-b)).comp x ((h.add_const a).sub_const b))).sub
      (((positiveSquareDeriv (x-a+b)).comp x ((h.sub_const a).add_const b)).sub
      ((positiveSquareDeriv (x-a-b)).comp x ((h.sub_const a).sub_const b)))
    simpa only [mul_one, Function.comp_def] using! hh
  have hm := monotone_of_hasDerivAt_nonneg hd (by intro x; exact mul_nonneg (by norm_num) (le_max_left _ _))
  have hl (x : ℝ) (hx : x ≤ -(a+b)) : U x = 0 := by
    dsimp [U,Q]
    rw [max_eq_right (show x+a+b ≤ 0 by linarith), max_eq_right (show x+a-b ≤ 0 by linarith),
        max_eq_right (show x-a+b ≤ 0 by linarith), max_eq_right (show x-a-b ≤ 0 by linarith)]
    ring
  have hr (x : ℝ) (hx : a+b ≤ x) : U x = 8*a*b := by
    dsimp [U,Q]
    rw [max_eq_left (show 0 ≤ x+a+b by linarith), max_eq_left (show 0 ≤ x+a-b by linarith),
        max_eq_left (show 0 ≤ x-a+b by linarith), max_eq_left (show 0 ≤ x-a-b by linarith)]
    ring
  refine ⟨?_, ?_, hd t⟩
  · exact (hl _ (min_le_left _ t)).symm.le.trans (hm (min_le_right _ _))
  · exact (hm (le_max_right (a+b) t)).trans (hr _ (le_max_left _ _)).le
