import Mathlib

theorem Conjectures.Bsd.ClosureLapExponentialMemory : (by classical exact ∀ {t : ℝ} (ht : 0 < t) (f g : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y), (∀ x, y < x → g x = f (x-y)) → (∀ x, x < y → g x = 0) → MeasureTheory.integral ((MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal (t⁻¹ * Real.exp (-t⁻¹*x))) (fun x => g x) = Real.exp (-t⁻¹*y) * MeasureTheory.integral ((MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun x => ENNReal.ofReal (t⁻¹ * Real.exp (-t⁻¹*x))) (fun x => f x)) := by
  classical
  intro t ht f g y hy hgt hlt
  let d : ℝ → ℝ := fun x => t⁻¹ * Real.exp (-t⁻¹ * x)
  have hd_nn : ∀ x, 0 ≤ d x := fun x => by dsimp only [d]; positivity
  have hd_meas : Measurable fun x : ℝ => ENNReal.ofReal (d x) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  have hd_lt_top : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (d x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hwd : ∀ h : ℝ → ℝ,
      MeasureTheory.integral
        ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (d x)) h =
      ∫ x in Set.Ioi (0 : ℝ), d x * h x := by
    intro h
    rw [integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt_top]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hd_nn x), smul_eq_mul]
  change MeasureTheory.integral
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (d x)) g =
    Real.exp (-t⁻¹ * y) * MeasureTheory.integral
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x => ENNReal.ofReal (d x)) f
  rw [hwd g, hwd f]
  have hae : (fun x => d x * g x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
      (Set.Ioi y).indicator (fun x => d x * f (x - y)) := by
    refine MeasureTheory.ae_restrict_of_ae ?_
    have hne_y : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ y := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne_y] with x hx
    rcases lt_or_gt_of_ne hx with hxy | hyx
    · have hnot : x ∉ Set.Ioi y := not_lt.mpr hxy.le
      rw [Set.indicator_of_notMem hnot, hlt x hxy, mul_zero]
    · rw [Set.indicator_of_mem hyx, hgt x hyx]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi y = Set.Ioi y := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt hy h, h⟩⟩
  calc (∫ x in Set.Ioi (0 : ℝ), d x * g x)
      = ∫ x in Set.Ioi (0 : ℝ), (Set.Ioi y).indicator (fun x => d x * f (x - y)) x :=
          MeasureTheory.integral_congr_ae hae
    _ = ∫ x in Set.Ioi (0 : ℝ) ∩ Set.Ioi y, d x * f (x - y) :=
          MeasureTheory.setIntegral_indicator measurableSet_Ioi
    _ = ∫ x in Set.Ioi y, d x * f (x - y) := by rw [hinter]
    _ = ∫ x : ℝ, (Set.Ioi y).indicator (fun x => d x * f (x - y)) x :=
          (MeasureTheory.integral_indicator measurableSet_Ioi).symm
    _ = ∫ u : ℝ, (Set.Ioi y).indicator (fun x => d x * f (x - y)) (u + y) :=
          (MeasureTheory.integral_add_right_eq_self _ y).symm
    _ = ∫ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u => Real.exp (-t⁻¹ * y) * (d u * f u)) u := by
          congr 1; ext u
          by_cases hu : (0 : ℝ) < u
          · have huy : y < u + y := by linarith
            rw [Set.indicator_of_mem huy, Set.indicator_of_mem hu, add_sub_cancel_right]
            dsimp only [d]
            have hexp : Real.exp (-t⁻¹ * (u + y)) = Real.exp (-t⁻¹ * y) * Real.exp (-t⁻¹ * u) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
          · have huy : u + y ∉ Set.Ioi y := by simp only [Set.mem_Ioi, not_lt]; linarith
            rw [Set.indicator_of_notMem huy, Set.indicator_of_notMem hu]
    _ = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t⁻¹ * y) * (d u * f u) :=
          MeasureTheory.integral_indicator measurableSet_Ioi
    _ = Real.exp (-t⁻¹ * y) * ∫ u in Set.Ioi (0 : ℝ), d u * f u :=
          MeasureTheory.integral_const_mul _ _
