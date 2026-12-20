import Conjectures.Erdos.P114.M0241
import Conjectures.Erdos.P114.M0351
import Conjectures.Erdos.P114.M0230
import Conjectures.Erdos.P114.M0350
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real
namespace EHP
theorem mul_unitCircle_image (r : ℝ) (hr : 0 < r) :
    (fun z : ℂ => (r : ℂ) * z) '' sphere (0 : ℂ) 1 = sphere 0 r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, hz1, mul_one]
  · intro hw
    have hw1 : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    refine ⟨w / (r : ℂ), ?_, ?_⟩
    · simp only [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, hw1, div_self hr.ne']
    · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      field_simp
theorem exterior_level_length_eq_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (r : ℝ) (hr : 1 < r) :
    μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} =
      ENNReal.ofReal (2 * Real.pi * r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹) := by
  let f : ℂ → ℂ := fun z => inverseFromMultiplier g ((r : ℂ) * z)
  let df : ℂ → ℂ := fun z => exteriorJacobian g (((r : ℂ) * z)⁻¹) * (r : ℂ)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ‖(r : ℂ) * z‖ = r := by
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz1, mul_one]
  have hinv (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ((r : ℂ) * z)⁻¹ ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_inv, hnorm z hz]
    exact (inv_lt_one₀ hr0).mpr hr
  have hder (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : HasStrictDerivAt f (df z) z := by
    have hd := (inverseFromMultiplier_hasDerivAt g hga ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr)).comp z ((hasDerivAt_id z).const_mul (r : ℂ))
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have ha : AnalyticAt ℂ f z := (inverseFromMultiplier_analyticAt g ((r : ℂ) * z)
      (by rw [hnorm z hz]; exact hr) hga).comp (f := fun z : ℂ => (r : ℂ) * z) hm
    have hd' : HasDerivAt f (df z) z := by simpa only [f, df, mul_one] using! hd
    rw [← hd'.deriv]
    exact ha.hasStrictDerivAt
  have hdf (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : df z ≠ 0 :=
    mul_ne_zero (exteriorJacobian_ne_zero p hn g hg0 hga hg _ (hinv z hz)) hrc
  have hi := inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg
  have hinj : InjOn f (sphere (0 : ℂ) 1) := by
    intro z hz w hw he
    exact mul_left_cancel₀ hrc (hi (by change 1 < ‖(r : ℂ) * z‖; rw [hnorm z hz]; exact hr)
      (by change 1 < ‖(r : ℂ) * w‖; rw [hnorm w hw]; exact hr) he)
  have him : f '' sphere (0 : ℂ) 1 = {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
    rw [exterior_inverse_level_image p hn _ hi (inverseFromMultiplier_power p g hg) r hr]
    dsimp only [f]
    rw [← image_image, mul_unitCircle_image r hr0]
  have hmeasure := hausdorffMeasure_image_eq_lintegral_deriv f df (sphere (0 : ℂ) 1)
    (isCompact_sphere 0 1) (by rw [hausdorffMeasure_unitCircle]; exact ENNReal.ofReal_lt_top)
    hinj hder hdf
  rw [him] at hmeasure
  have hdfc : ContinuousOn df (sphere (0 : ℂ) 1) := by
    intro z hz
    have hm : AnalyticAt ℂ (fun z : ℂ => (r : ℂ) * z) z := analyticAt_const.mul analyticAt_id
    have hm0 : (r : ℂ) * z ≠ 0 := norm_pos_iff.mp (by rw [hnorm z hz]; exact hr0)
    have hdi : AnalyticAt ℂ (fun z : ℂ => ((r : ℂ) * z)⁻¹) z := hm.inv hm0
    exact (((exteriorJacobian_analytic g hga _ (hinv z hz)).comp
      (f := fun z : ℂ => ((r : ℂ) * z)⁻¹) hdi).mul analyticAt_const).continuousAt.continuousWithinAt
  have hmean : Real.circleAverage (fun z => ‖df z‖) 0 1 =
      r * Real.circleAverage (fun t => ‖exteriorJacobian g t‖) 0 r⁻¹ := by
    calc
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z⁻¹)‖) 0 1 := by
        rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
        apply Real.circleAverage_congr_sphere
        intro z _
        simp only [df, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          mul_inv_rev, smul_eq_mul, mul_comm]
      _ = r * Real.circleAverage (fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖) 0 1 := by
        rw [Real.circleAverage_zero_one_congr_inv
          (f := fun z : ℂ => ‖exteriorJacobian g ((r : ℂ)⁻¹ * z)‖)]
      _ = _ := by
        conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
        simp only [Complex.ofReal_inv, add_zero]
  rw [hmeasure]
  have hm : (∫⁻ z in sphere (0 : ℂ) 1, (‖df z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖df z‖) 0 1) := by
    simpa only [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using
      lintegral_unitCircle_norm_eq_average df hdfc
  rw [hm, hmean]
  congr 1
  ring
end EHP
