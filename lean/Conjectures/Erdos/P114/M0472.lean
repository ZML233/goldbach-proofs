import Conjectures.Erdos.P114.M0418
import Conjectures.Erdos.P114.M0458
noncomputable section
open MeasureTheory Filter Set Polynomial
open scoped ENNReal NNReal
namespace EHP
theorem lintegral_Icc_translate (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ x in Icc a b, f (x+c)) = ∫⁻ x in Icc (a+c) (b+c), f x := by
  have hm (x : ℝ) : x+c ∈ Icc (a+c) (b+c) ↔ x ∈ Icc a b := by
    simp only [mem_Icc, add_le_add_iff_right]
  calc
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f (x+c) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro x
      simp only [Set.indicator_apply,hm]
    _ = ∫⁻ x : ℝ, (Icc (a+c) (b+c)).indicator f x :=
      lintegral_add_right_eq_self (μ:=volume) _ c
    _ = _ := lintegral_indicator measurableSet_Icc _
theorem lintegral_Icc_double (f : ℝ → ℝ≥0∞) (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ x in Icc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Icc (0:ℝ) T, f x) +
      ∫⁻ x in Icc (0:ℝ) T, f (x+T) := by
  have hs : (∫⁻ x in Ioc (0:ℝ) (2*T), f x) =
      (∫⁻ x in Ioc (0:ℝ) T, f x) + ∫⁻ x in Ioc T (2*T), f x := by
    rw [← Ioc_union_Ioc_eq_Ioc hT (by linarith : T ≤ 2*T),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have ht := lintegral_Icc_translate f 0 T T
  rw [zero_add,show T+T=2*T by ring] at ht
  rw [ht]
  simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using hs
theorem lintegral_positive_normal_projection (z : ℂ) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (normalProjection θ z)) =
      2*(‖z‖₊:ℝ≥0∞) := by
  have hm : Measurable (fun θ : ℝ => ENNReal.ofReal (normalProjection θ z)) := by
    unfold normalProjection
    fun_prop
  rw [lintegral_Icc_double _ Real.pi Real.pi_pos.le]
  simp_rw [normalProjection_add_pi]
  rw [← lintegral_add_left hm]
  have he (θ : ℝ) : ENNReal.ofReal (normalProjection θ z) +
      ENNReal.ofReal (-normalProjection θ z) = ENNReal.ofReal |normalProjection θ z| := by
    by_cases hh : 0 ≤ normalProjection θ z
    · rw [abs_of_nonneg hh,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hh),add_zero]
    · have hh' := le_of_not_ge hh
      rw [abs_of_nonpos hh',ENNReal.ofReal_of_nonpos hh',zero_add]
  simp_rw [he]
  exact lintegral_absolute_normal_projection z
theorem lintegral_positive_height_indicator_le (r H : ℝ) :
    (∫⁻ h in Ioo (0:ℝ) H, (if h<r then (1:ℝ≥0∞) else 0)) ≤ ENNReal.ofReal r := by
  classical
  have he : (fun h : ℝ => if h<r then (1:ℝ≥0∞) else 0) =
      (Iio r).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext h
    simp only [Set.indicator_apply,mem_Iio]
  rw [he,lintegral_indicator measurableSet_Iio]
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [Measure.restrict_apply measurableSet_Iio]
  have hsub : Iio r ∩ Ioo (0:ℝ) H ⊆ Ioo 0 r := by
    rintro h ⟨hr,hh⟩
    exact ⟨hh.1,hr⟩
  exact (measure_mono hsub).trans_eq (Real.volume_Ioo.trans (by simp))
theorem lintegral_root_above_height_le (z : ℂ) (H : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      (if h<normalProjection θ z then (1:ℝ≥0∞) else 0)) ≤
        2*(‖z‖₊:ℝ≥0∞) := by
  calc
    _ ≤ ∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (normalProjection θ z) :=
      lintegral_mono (fun θ => lintegral_positive_height_indicator_le _ H)
    _ = _ := lintegral_positive_normal_projection z
end EHP
