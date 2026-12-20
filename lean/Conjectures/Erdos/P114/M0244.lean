import Conjectures.Erdos.P114.M0231
import Conjectures.Erdos.P114.M0101
import Mathlib.Analysis.Analytic.Uniqueness
noncomputable section
open Polynomial Complex MeasureTheory Metric Set
open scoped ENNReal NNReal Topology
namespace EHP
theorem mobius_analyticAt (β w : ℂ) (hw : 1 - β * w ≠ 0) :
    AnalyticAt ℂ (mobius β) w := by
  have hi : AnalyticAt ℂ (fun z : ℂ => z) w := analyticAt_id
  have hb : AnalyticAt ℂ (fun _ : ℂ => β) w := analyticAt_const
  have ho : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) w := analyticAt_const
  have hd : AnalyticAt ℂ (fun z : ℂ => 1 - β * z) w := ho.sub (hb.mul hi)
  exact hi.div hd hw
theorem lintegral_mobius_real_interval (β : ℂ) (a b : ℝ)
    (hpole : ∀ t ∈ Icc a b, 1 - β * (t : ℂ) ≠ 0)
    (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ w in mobius β '' (Complex.ofReal '' Icc a b), g w ∂(μH[1] : Measure ℂ) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (1 / ‖1 - β * (t : ℂ)‖ ^ 2) *
        g (mobius β (t : ℂ)) := by
  let S : Set ℂ := Complex.ofReal '' Icc a b
  let df : ℂ → ℂ := fun w => 1 / (1 - β * w) ^ 2
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] S < ⊤ := by
    rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
    simp [hausdorffMeasure_real, Real.volume_Icc]
  have hn (w : ℂ) (hw : w ∈ S) : 1 - β * w ≠ 0 := by
    rcases hw with ⟨t, ht, rfl⟩
    exact hpole t ht
  have hd (w : ℂ) (hw : w ∈ S) : HasStrictDerivAt (mobius β) (df w) w := by
    convert (mobius_analyticAt β w (hn w hw)).hasStrictDerivAt using 1
    exact (mobius_hasDerivAt (hn w hw)).deriv.symm
  have hdf : ContinuousOn df S := by
    exact (continuousOn_const (c := (1 : ℂ))).div
      (((continuousOn_const (c := (1 : ℂ))).sub ((continuousOn_const (c := β)).mul continuousOn_id)).pow 2)
      (fun w hw => pow_ne_zero 2 (hn w hw))
  have hm : Measurable (mobius β) := by unfold mobius; fun_prop
  have h := weighted_hausdorff_image (mobius β) df S hS hfinite
    ((mobius_injOn β).mono (by intro w hw; exact hn w hw)) hm hdf hd
    (fun w hw => one_div_ne_zero (pow_ne_zero 2 (hn w hw))) g hg
  have hnorm (w : ℂ) : (‖df w‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (1 / ‖1 - β * w‖ ^ 2) := by
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    simp only [df, norm_div, norm_one, norm_pow]
  simp_rw [hnorm] at h
  rw [← map_ofReal_restrict (Icc a b)] at h
  have hmeas : Measurable (fun w => ENNReal.ofReal (1 / ‖1 - β * w‖ ^ 2) *
      g (mobius β w)) := by
    exact (show Measurable (fun w : ℂ => ENNReal.ofReal
      (1 / ‖1 - β * w‖ ^ 2)) by fun_prop).mul (hg.comp hm)
  rw [lintegral_map hmeas Complex.continuous_ofReal.measurable] at h
  exact h
theorem inverse_mobius_real_interval_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (β : ℂ) (a b : ℝ)
    (hpole : ∀ t ∈ Icc a b, 1 - β * (t : ℂ) ≠ 0) :
    μH[1] (p.eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc a b))) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (1 / ‖1 - β * (t : ℂ)‖ ^ 2) *
        inverseSpeed p (mobius β (t : ℂ)) := by
  let S : Set ℂ := Complex.ofReal '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hnS (w : ℂ) (hw : w ∈ S) : 1 - β * w ≠ 0 := by
    rcases hw with ⟨t, ht, rfl⟩
    exact hpole t ht
  have ha : ∀ w ∈ S, AnalyticAt ℂ (mobius β) w := fun w hw =>
    mobius_analyticAt β w (hnS w hw)
  have hc : ContinuousOn (mobius β) S := fun w hw => (ha w hw).continuousAt.continuousWithinAt
  have hfin : μH[1] (mobius β '' S) < ⊤ := by
    apply hausdorffMeasure_image_lt_top_of_strictDerivAt (mobius β) S hS
    · rw [Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl (by norm_num))]
      simp [hausdorffMeasure_real, Real.volume_Icc]
    · exact fun w hw => ⟨_, (ha w hw).hasStrictDerivAt⟩
  rw [inverse_length_compact p hn _ (hS.image_of_continuousOn hc) hfin]
  exact lintegral_mobius_real_interval β a b hpole (inverseSpeed p)
    (inverseSpeed_measurable p hn)
theorem imaginary_mobius_real_no_pole (τ t : ℝ) :
    1 - (τ : ℂ) * I * (t : ℂ) ≠ 0 := by
  intro h
  have H := norm_imaginary_mobius_denominator_sq τ t
  rw [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at H
  nlinarith [mul_nonneg (sq_nonneg τ) (sq_nonneg t)]
end EHP
