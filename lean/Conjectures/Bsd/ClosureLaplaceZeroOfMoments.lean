import Mathlib

theorem Conjectures.Bsd.ClosureLaplaceZeroOfMoments : (
by classical exact ∀ (f : ℝ → ℝ) (t : ℝ), Continuous f → 0 ≤ t → (∀ n : ℕ, MeasureTheory.IntegrableOn (fun x : ℝ => f x * Real.exp (-(2 * ((n : ℝ) + 1)) * x)) (Set.Ioi 0) ∧ (∫ x in Set.Ioi (0 : ℝ), f x * Real.exp (-(2 * ((n : ℝ) + 1)) * x)) = 0) → f t = 0
) := by
  intro f t hf ht h
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun x => Real.exp (-2 * x) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => f x * Real.exp (-2 * x) := ⟨_, rfl⟩
  have hyc : Continuous y := by
    rw [hy]; exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hFc : Continuous F := by
    rw [hF]; exact hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hmono : ∀ (n : ℕ) (x : ℝ), (y x) ^ n * F x = f x * Real.exp (-(2 * ((n : ℝ) + 1)) * x) := by
    intro n x
    simp only [hy, hF]
    rw [show -(2 * ((n : ℝ) + 1)) * x = (n : ℝ) * (-2 * x) + (-2 * x) by ring, Real.exp_add,
      Real.exp_nat_mul]
    ring
  have hFi : MeasureTheory.IntegrableOn F (Set.Ioi 0) := by
    have e : ∀ x, f x * Real.exp (-(2 * (((0 : ℕ) : ℝ) + 1)) * x) = F x := fun x => by
      rw [← hmono 0 x, pow_zero, one_mul]
    exact (h 0).1.congr_fun (fun x _ => e x) measurableSet_Ioi
  have hyI : ∀ x : ℝ, 0 ≤ x → y x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [hy]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hint : ∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 1) →
      MeasureTheory.IntegrableOn (fun x => φ (y x) * F x) (Set.Ioi 0) := by
    intro φ hφ
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
    refine MeasureTheory.Integrable.bdd_mul (c := C) hFi ?_ ?_
    · have hc : ContinuousOn (fun x => φ (y x)) (Set.Ioi 0) :=
        hφ.comp hyc.continuousOn (fun x hx => hyI x (le_of_lt hx))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall (fun x hx => hC _ (hyI x (le_of_lt hx))))
  have hpoly : ∀ p : Polynomial ℝ, ∫ x in Set.Ioi (0 : ℝ), p.eval (y x) * F x = 0 := by
    intro p
    have hsum : ∀ x, p.eval (y x) * F x =
        ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ((y x) ^ i * F x) := by
      intro x
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [hsum]
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [MeasureTheory.integral_const_mul]
      simp_rw [hmono i]
      rw [(h i).2, mul_zero]
    · intro i _
      refine MeasureTheory.Integrable.const_mul ?_ _
      exact (h i).1.congr_fun (fun x _ => (hmono i x).symm) measurableSet_Ioi
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) →
      ∫ x in Set.Ioi (0 : ℝ), g (y x) * F x = 0 := by
    intro g hg
    have hbound : ∀ ε > 0, ‖∫ x in Set.Ioi (0 : ℝ), g (y x) * F x‖ ≤
        ε * ∫ x in Set.Ioi (0 : ℝ), ‖F x‖ := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε hε
      have hpc : ContinuousOn (fun u => p.eval u) (Set.Icc 0 1) := p.continuous.continuousOn
      have e1 : ∫ x in Set.Ioi (0 : ℝ), g (y x) * F x =
          ∫ x in Set.Ioi (0 : ℝ), (g (y x) - p.eval (y x)) * F x := by
        simp_rw [sub_mul]
        rw [MeasureTheory.integral_sub (hint g hg) (hint _ hpc), hpoly p, sub_zero]
      rw [e1]
      calc ‖∫ x in Set.Ioi (0 : ℝ), (g (y x) - p.eval (y x)) * F x‖
          ≤ ∫ x in Set.Ioi (0 : ℝ), ε * ‖F x‖ := by
            refine MeasureTheory.norm_integral_le_of_norm_le (hFi.norm.const_mul ε) ?_
            refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
              (Filter.Eventually.of_forall (fun x hx => ?_))
            rw [norm_mul, Real.norm_eq_abs (g (y x) - p.eval (y x))]
            have hq := hp (y x) (hyI x (le_of_lt hx))
            rw [abs_sub_comm] at hq
            exact mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)
        _ = ε * ∫ x in Set.Ioi (0 : ℝ), ‖F x‖ := MeasureTheory.integral_const_mul ε _
    by_contra hI
    have hIpos : 0 < ‖∫ x in Set.Ioi (0 : ℝ), g (y x) * F x‖ := norm_pos_iff.mpr hI
    have hC0 : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), ‖F x‖ :=
      MeasureTheory.integral_nonneg (fun x => norm_nonneg _)
    set I := ‖∫ x in Set.Ioi (0 : ℝ), g (y x) * F x‖ with hIdef
    set C := ∫ x in Set.Ioi (0 : ℝ), ‖F x‖ with hCdef
    have h1 := hbound (I / (2 * (C + 1))) (by positivity)
    have h2 : I / (2 * (C + 1)) * C < I := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpos : ∀ s : ℝ, 0 < s → f s = 0 := by
    intro s hs
    by_contra hfs
    have hys : 0 < y s := by simp only [hy]; exact Real.exp_pos _
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = y s / 2 := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; positivity
    have hgc : Continuous (fun u : ℝ => max (u - δ) 0 * F (Real.log (max u δ) / -2)) := by
      refine ((continuous_id.sub continuous_const).max continuous_const).mul ?_
      refine hFc.comp ?_
      refine Continuous.div_const ?_ _
      refine Continuous.log (continuous_id.max continuous_const) (fun u => ?_)
      exact (lt_of_lt_of_le hδ (le_max_right u δ)).ne'
    have key := hcont _ hgc.continuousOn
    have hk : ∀ x, max (y x - δ) 0 * F (Real.log (max (y x) δ) / -2) * F x =
        max (y x - δ) 0 * (F x * F x) := by
      intro x
      by_cases hx : δ < y x
      · rw [max_eq_left hx.le]
        have hl : Real.log (y x) / -2 = x := by
          simp only [hy, Real.log_exp]; ring
        rw [hl]; ring
      · rw [max_eq_right (by linarith : y x - δ ≤ 0)]; ring
    simp_rw [hk] at key
    have hkc : Continuous (fun x => max (y x - δ) 0 * (F x * F x)) :=
      ((hyc.sub continuous_const).max continuous_const).mul (hFc.mul hFc)
    have hkint : MeasureTheory.IntegrableOn (fun x => max (y x - δ) 0 * (F x * F x)) (Set.Ioi 0) :=
      (hint _ hgc.continuousOn).congr_fun (fun x _ => hk x) measurableSet_Ioi
    have hpos' : 0 < ∫ x in Set.Ioi (0 : ℝ), max (y x - δ) 0 * (F x * F x) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hkint]
      · refine IsOpen.measure_pos _ (hkc.isOpen_support.inter isOpen_Ioi) ⟨s, ?_, hs⟩
        have hsd : 0 < y s - δ := by rw [hδdef]; linarith
        have hFs : F s ≠ 0 := by
          simp only [hF]; exact mul_ne_zero hfs (Real.exp_pos _).ne'
        simp only [Function.mem_support]
        rw [max_eq_left hsd.le]
        exact mul_ne_zero hsd.ne' (mul_ne_zero hFs hFs)
      · exact Filter.Eventually.of_forall (fun x => mul_nonneg (le_max_right _ _) (mul_self_nonneg _))
    linarith
  rcases ht.lt_or_eq with htpos | ht0
  · exact hpos t htpos
  · subst ht0
    have h1 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0)) :=
      hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (fun x hx => (hpos x hx).symm))
    exact tendsto_nhds_unique h1 h2
