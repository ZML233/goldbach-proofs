import Conjectures.Erdos.P114.M0207
import Conjectures.Erdos.P114.M0230
import Conjectures.Erdos.P114.M0394
import Conjectures.Erdos.P114.M0395
import Conjectures.Erdos.P114.M0041
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace EHP
theorem weighted_hausdorff_image_local (f df : ℂ → ℂ) (S : Set ℂ)
    (hS : IsCompact S) (hfinite : μH[1] S < ⊤) (hinj : InjOn f S)
    (hdfc : ContinuousOn df S)
    (hderiv : ∀ z ∈ S, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ S, df z ≠ 0) (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in f '' S, g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ z in S, (‖df z‖₊ : ℝ≥0∞) * g (f z) ∂(μH[1] : Measure ℂ) := by
  have hf : ContinuousOn f S := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  let F := S.piecewise f (fun _ => 0)
  have hFm : Measurable F := hf.measurable_piecewise continuous_const.continuousOn hS.measurableSet
  have hF (z : ℂ) (hz : z ∈ S) : F z = f z := piecewise_eq_of_mem _ _ _ hz
  have hFc : ContinuousOn F S := hf.congr hF
  have hFi : InjOn F S := by
    intro z hz w hw he
    exact hinj hz hw (by simpa only [hF z hz, hF w hw] using he)
  have him : F '' S = f '' S := image_congr hF
  have hμ : imageLengthMeasure F S = imageLengthMeasure f S := by
    unfold imageLengthMeasure
    congr 2
    funext z
    exact hF z z.property
  rw [← him, ← map_imageLengthMeasure F S hS hFc hFi hFm, lintegral_map hg hFm,
    hμ, imageLengthMeasure_eq_withDensity f df S hS hfinite hinj hderiv hdf]
  have hdmeas : AEMeasurable (fun z => (‖df z‖₊ : ℝ≥0∞))
      ((μH[1] : Measure ℂ).restrict S) := hdfc.eNorm.aemeasurable hS.measurableSet
  refine (lintegral_withDensity_eq_lintegral_mul₀ hdmeas ((hg.comp hFm).aemeasurable)).trans ?_
  apply setLIntegral_congr_fun hS.measurableSet
  intro z hz
  dsimp only [Pi.mul_apply, Function.comp_def]
  rw [hF z hz]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
theorem weighted_unitCircle_image_eq_average (f df : ℂ → ℂ) (B : ℂ[X])
    (hinj : InjOn f (sphere (0 : ℂ) 1))
    (hdfc : ContinuousOn df (sphere (0 : ℂ) 1))
    (hderiv : ∀ z ∈ sphere (0 : ℂ) 1, HasStrictDerivAt f (df z) z)
    (hdf : ∀ z ∈ sphere (0 : ℂ) 1, df z ≠ 0) :
    (∫⁻ w in f '' sphere (0 : ℂ) 1, ENNReal.ofReal (‖B.eval w‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖ * ‖B.eval (f z)‖ ^ 2) 0 1) := by
  have hf : ContinuousOn f (sphere (0 : ℂ) 1) := fun z hz =>
    (hderiv z hz).hasDerivAt.continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun z => df z * (B.eval (f z)) ^ 2) (sphere (0 : ℂ) 1) :=
    hdfc.mul ((B.continuous.comp_continuousOn hf).pow 2)
  rw [weighted_hausdorff_image_local f df (sphere (0 : ℂ) 1) (isCompact_sphere 0 1)
    (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hdfc hderiv hdf _ (by fun_prop)]
  have he : (∫⁻ z in sphere (0 : ℂ) 1,
      (‖df z‖₊ : ℝ≥0∞) * ENNReal.ofReal (‖B.eval (f z)‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∫⁻ z in sphere (0 : ℂ) 1, ENNReal.ofReal ‖df z * (B.eval (f z)) ^ 2‖ ∂(μH[1] : Measure ℂ) := by
    apply lintegral_congr
    intro z
    rw [norm_mul, norm_pow, ENNReal.ofReal_mul (norm_nonneg _)]
    congr 1
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [he, lintegral_unitCircle_norm_eq_average _ hw]
  congr 2
  apply Real.circleAverage_congr_sphere
  intro z _
  simp only [norm_mul, norm_pow]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators
namespace EHP
theorem weighted_scaleRoots_eq_exterior_mean
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi *
        Real.circleAverage (fun z => ‖weightedExteriorFunction B g H z‖ ^ 2) 0 t) := by
  obtain ⟨him, hi, hdc, hd, hne⟩ := scaledExteriorInverse_geometry p hp hn hcv g hg0 hga hg t ht ht1
  rw [← him, weighted_unitCircle_image_eq_average _ _ _ hi hdc hd hne]
  congr 1
  congr 1
  calc
    _ = Real.circleAverage (fun z => ‖weightedExteriorFunction B g H ((t : ℂ) / z)‖ ^ 2) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      exact (weightedExteriorFunction_circle_norm B g H hH t ht ht1 z
        (by simpa only [abs_one] using hz)).symm
    _ = Real.circleAverage (fun z => ‖weightedExteriorFunction B g H ((t : ℂ) * z)‖ ^ 2) 0 1 := by
      simp only [div_eq_mul_inv]
      exact Real.circleAverage_zero_one_congr_inv
        (f := fun z => ‖weightedExteriorFunction B g H ((t : ℂ) * z)‖ ^ 2)
    _ = _ := by
      conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
      simp only [add_zero]
theorem weighted_scaleRoots_eq_exterior_series
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∑' k : ℕ, ENNReal.ofReal
        ((2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
          (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
  rw [weighted_scaleRoots_eq_exterior_mean p B hp hn hcv g hg0 hga hg H hH t ht ht1]
  have hs := (analytic_circle_parseval (weightedExteriorFunction B g H) t ht
    ((weightedExteriorFunction_analytic B g H hga hHa).mono (closedBall_subset_ball ht1))).mul_left
      (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
        (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi *
        Real.circleAverage (fun z => ‖weightedExteriorFunction B g H z‖ ^ 2) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm
theorem weighted_exterior_parseval
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    (∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
      ∑' k : ℕ, ENNReal.ofReal
        (2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
          (k.factorial : ℂ)‖ ^ 2) := by
  apply ennreal_nonnegative_series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial : ℂ)‖ ^ 2) (fun k => by positivity)
    (fun t : ℝ => ∫⁻ z in lemniscate (p.scaleRoots (t : ℂ)),
      ENNReal.ofReal (‖(B.scaleRoots (t : ℂ)).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)) _
  · have hc := (continuous_polynomial_weighted_circle_scaleRoots p B hp hn).comp
      Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact weighted_scaleRoots_eq_exterior_series p B hp hn hcv g hg0 hga hg H hHa hH
theorem weighted_lemniscate_length_ge_leadingCoeff
    (p B : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ENNReal.ofReal (2 * Real.pi * ‖B.leadingCoeff‖ ^ 2) ≤
      ∫⁻ z in lemniscate p, ENNReal.ofReal (‖B.eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn g hg0 hga
    (fun t ht => (hg t ht).1)
  rw [weighted_exterior_parseval p B hp hn hcv g hg0 hga (fun t ht => (hg t ht).1)
    H hHa (fun t ht => (hH t ht).1)]
  have h := le_tsum (fun k : ℕ => ENNReal.ofReal
    (2 * Real.pi * ‖iteratedDeriv k (weightedExteriorFunction B g H) 0 /
      (k.factorial : ℂ)‖ ^ 2)) 0
  simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    weightedExteriorFunction_zero B g H hg0 hH0] using h
end EHP
end
end
