import Mathlib

theorem Conjectures.Bsd.ClosureBsdMatrixNonposDerivLeft : (by classical exact ∀ {f f' : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f (f' x) (Set.Iic x) x) (C : ℝ) (hn : ∀ x ∈ Set.Ioc a b, f' x ≤ C * f x) (ha : f a = 0), f b ≤ 0) := by
  have le_of_deriv_left_nonpos : ∀ {f f' : ℝ → ℝ} {a b : ℝ}, a ≤ b →
      ContinuousOn f (Set.Icc a b) →
      (∀ x ∈ Set.Ioc a b, HasDerivWithinAt f (f' x) (Set.Iic x) x) →
      (∀ x ∈ Set.Ioc a b, f' x ≤ 0) → f b ≤ f a := by
    intro f f' a b h hc hd hn
    have mx x (hx : x ∈ Set.Ico (-b) (-a)) : -x ∈ Set.Ioc a b :=
      ⟨by linarith [hx.2], neg_le.mp hx.1⟩
    have hd' : ∀ x ∈ Set.Ico (-b) (-a),
        HasDerivWithinAt (fun t => - f (-t)) (f' (-x)) (Set.Ici x) x := by
      intro x hx
      simpa [Function.comp_def] using! ((hd _ (mx x hx)).scomp x
        ((hasDerivWithinAt_id x (Set.Ici x)).neg) (fun y hy => (neg_le_neg hy : -y ≤ -x))).neg
    have hc' : ContinuousOn (fun x => - f (-x)) (Set.Icc (-b) (-a)) :=
      (hc.comp continuous_neg.continuousOn (fun x (hx : x ∈ Set.Icc (-b) (-a)) =>
        ⟨by linarith [hx.2], neg_le.mp hx.1⟩)).neg
    simpa using image_le_of_deriv_right_le_deriv_boundary (f' := fun x => f' (-x))
      (B := fun _ => - f b) (B' := fun _ => 0) hc' hd' (by simp) continuousOn_const
      (by intro x _; exact hasDerivWithinAt_const ..) (fun x hx => hn _ (mx x hx))
      (Set.right_mem_Icc.mpr (neg_le_neg h))
  intro f f' a b h hc hd C hn ha
  have le : Real.exp (-C * b) * f b ≤ Real.exp (-C * a) * f a := by
    refine le_of_deriv_left_nonpos (f := fun x => Real.exp (-C * x) * f x)
      (f' := fun x => Real.exp (-C * x) * (-C * 1) * f x + Real.exp (-C * x) * f' x)
      h (ContinuousOn.mul (by fun_prop) hc) ?_ ?_
    · intro x hx
      exact ((hasDerivWithinAt_id _ _).const_mul (-C)).exp.mul (hd x hx)
    · intro x hx
      linarith [mul_le_mul_of_nonneg_left (hn x hx) (Real.exp_pos (-C * x)).le]
  rw [ha, mul_zero] at le
  exact nonpos_of_mul_nonpos_right le (Real.exp_pos _)

