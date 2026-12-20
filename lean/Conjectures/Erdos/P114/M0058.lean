import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic
section
noncomputable section
open Complex Real MeasureTheory Set Filter
namespace EHP
theorem polar_symm_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply,circleMap_zero_re,circleMap_zero_im,
    -Complex.ofReal_cos,-Complex.ofReal_sin]
theorem integrable_polar_transform (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hpolar : Measurable (fun x : ℝ × ℝ => Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.mul (hm.comp hpolar)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)
  have hnorm :
      (∫⁻ x : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ‖x.1*f (Complex.polarCoord.symm x)‖)=
      ∫⁻ z : ℂ, ENNReal.ofReal ‖f z‖ := by
    rw [← he,polarCoord_target]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    change ENNReal.ofReal |x.1*f (Complex.polarCoord.symm x)| =
      ENNReal.ofReal x.1 * ENNReal.ofReal |f (Complex.polarCoord.symm x)|
    rw [abs_mul,abs_of_pos hx.1,ENNReal.ofReal_mul hx.1.le]
  rw [hnorm]
  exact (hasFiniteIntegral_iff_norm f).mp hi.hasFiniteIntegral
theorem integral_polar_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r,θ))) =
      2*Real.pi*circleAverage f 0 r := by
  simp_rw [polar_symm_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he := ((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi+2*Real.pi=Real.pi := by ring
  simp only [hπ,zero_add,Function.comp_def] at he
  rw [he,circleAverage,smul_eq_mul]
  field_simp
theorem integral_complex_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage f 0 r := by
  have ht := integrable_polar_transform f hm hi
  rw [← Complex.integral_comp_polarCoord_symm f,polarCoord_target]
  simp only [smul_eq_mul]
  have ht' : IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using ht
  have hprod := setIntegral_prod _ ht'
  simp only [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-Real.pi) Real.pi, r*f (Complex.polarCoord.symm (r,θ))) = _
  rw [integral_const_mul,integral_polar_angle_eq_circleAverage]
  ring
end EHP
end
end
section
noncomputable section
open Complex Real MeasureTheory Set Filter Metric
namespace EHP
theorem circleAverage_norm_indicator (f : ℂ → ℝ) (S : Set ℝ) (r : ℝ) (hr : 0 ≤ r) :
    circleAverage ((fun z : ℂ => ‖z‖) ⁻¹' S |>.indicator f) 0 r =
      S.indicator (fun t => circleAverage f 0 t) r := by
  classical
  by_cases hrs : r ∈ S
  · rw [Set.indicator_of_mem hrs]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
    exact Set.indicator_of_mem (show z ∈ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
  · rw [Set.indicator_of_notMem hrs]
    calc
      _ = circleAverage (fun _ : ℂ => (0:ℝ)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
        exact Set.indicator_of_notMem (show z ∉ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
      _ = 0 := circleAverage_const 0 0 r
theorem integral_annulus_circleAverage (f : ℂ → ℝ) (hm : Measurable f)
    (a b : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b)) :
    (∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, f z)=
      ∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hind := integral_complex_circleAverage (S.indicator f)
    (hm.indicator hS) (hi.integrable_indicator hS)
  rw [integral_indicator hS] at hind
  rw [hind]
  have he : (∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage (S.indicator f) 0 r)=
      ∫ r in Ioi (0:ℝ), (Ioo a b).indicator
        (fun r => 2*Real.pi*r*circleAverage f 0 r) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [show circleAverage (S.indicator f) 0 r=
      (Ioo a b).indicator (fun t => circleAverage f 0 t) r from
        circleAverage_norm_indicator f (Ioo a b) r hr.le]
    by_cases hab : r ∈ Ioo a b <;> simp [Set.indicator,hab]
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := by intro r hr; exact ha.trans_lt hr.1
  rw [Set.inter_eq_left.mpr hsub]
end EHP
end
end
