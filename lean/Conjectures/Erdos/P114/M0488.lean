import Conjectures.Erdos.P114.M0472
noncomputable section
open MeasureTheory Filter Set Polynomial
open scoped ENNReal NNReal
namespace EHP
theorem lintegral_Ioi_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f (-h)) = ∫⁻ h in Iio (0:ℝ), f h := by
  calc
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f (-h) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro h
      simp only [Set.indicator_apply,mem_Ioi,mem_Iio,neg_lt_zero]
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f h :=
      lintegral_neg_eq_self (μ:=volume) _
    _ = _ := lintegral_indicator measurableSet_Iio _
theorem lintegral_Ioi_add_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f h) + (∫⁻ h in Ioi (0:ℝ), f (-h)) =
      ∫⁻ h : ℝ, f h := by
  rw [lintegral_Ioi_comp_neg,Measure.restrict_congr_set Iio_ae_eq_Iic]
  simpa only [compl_Ioi] using lintegral_add_compl f (s:=Ioi (0:ℝ)) measurableSet_Ioi
theorem lintegral_full_turn_positive_heights (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f))
    (hsym : ∀ θ h : ℝ, f (θ+Real.pi) h=f θ (-h)) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioi (0:ℝ), f θ h) =
      ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, f θ h := by
  have hm : Measurable (fun θ : ℝ => ∫⁻ h in Ioi (0:ℝ), f θ h) :=
    hf.lintegral_prod_right
  rw [lintegral_Icc_double _ Real.pi Real.pi_pos.le]
  simp_rw [hsym]
  rw [← lintegral_add_left hm]
  exact lintegral_congr (fun θ => lintegral_Ioi_add_comp_neg (f θ))
theorem polynomialAngularCount_zero_eq (F : ℂ[X]) (θ h : ℝ) :
    polynomialAngularCount F 0 θ h =
      curveIntersectionCount {z : ℂ | (F.eval z).im=0} θ h := by
  rw [polynomial_intersection_count_eq]
  simp only [polynomialAngularCount,targetAngleCount,sliceIntersectionParameters,
    Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul]
set_option maxHeartbeats 1000000 in
theorem positive_height_missing_intersections (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioi (0:ℝ),
      (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 θ h) =
        ENNReal.ofReal (2*lineDeficit F) := by
  have hm : Measurable (fun v : ℝ×ℝ =>
      (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 v.1 v.2) := by
    apply measurable_const.sub
    simpa only [Function.comp_def] using! (measurable_polynomialAngularCount F).comp
      (show Measurable (fun v : ℝ×ℝ => (0,v)) by fun_prop)
  rw [lintegral_full_turn_positive_heights
    (fun θ h => (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 θ h) hm]
  · simp_rw [polynomialAngularCount_zero_eq]
    exact (lineDeficit_crofton F hF hn).symm
  · intro θ h
    simp only [polynomialAngularCount_zero_eq,curveIntersectionCount_add_pi]
theorem bounded_positive_height_missing_intersections (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (H : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 θ h) ≤
        ENNReal.ofReal (2*lineDeficit F) := by
  rw [← positive_height_missing_intersections F hF hn]
  exact lintegral_mono (fun θ => lintegral_mono_set Ioo_subset_Ioi_self)
end EHP
