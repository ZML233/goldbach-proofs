import Conjectures.Erdos.P114.M0490
import Conjectures.Erdos.P114.M0600
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem targetDiskLineSlice_eq_truncation (p : ℂ[X]) (φ T : ℝ) :
    targetDiskLineSlice p φ T=
      inverseLineTruncation (C (Complex.exp (-(φ:ℂ)*Complex.I))*p) T := by
  have hc : Complex.exp (-(φ:ℂ)*Complex.I)≠0 := Complex.exp_ne_zero _
  have hnorm : ‖Complex.exp (-(φ:ℂ)*Complex.I)‖=1 := by
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-φ)
  ext z
  rw [mem_inverseLineTruncation,natDegree_C_mul hc]
  simp only [targetDiskLineSlice,mem_ofPred_eq,eval_mul,eval_C,norm_mul,hnorm,one_mul]
  exact and_comm
theorem targetDiskLineSlice_projection_lt_top (p : ℂ[X]) (hn : 0 < p.natDegree)
    (φ θ T : ℝ) :
    (∫⁻ h : ℝ, curveIntersectionCount (targetDiskLineSlice p φ T) θ h)<⊤ := by
  let q := C (Complex.exp (-(φ:ℂ)*Complex.I))*p
  have hq : 0 < q.natDegree := by
    dsimp [q]
    rwa [natDegree_C_mul (Complex.exp_ne_zero _)]
  rw [targetDiskLineSlice_eq_truncation]
  have hm : MeasurableSet (inverseLineTruncation q T) := q.continuous.measurable
    ((isCompact_Icc.image Complex.continuous_ofReal).measurableSet)
  exact ((polynomial_projection_properties q hq _ hm
    (fun z hz => ((mem_inverseLineTruncation q T z).mp hz).1)).2 θ).trans_lt
      (inverse_line_segment_length_lt_top q hq _ _)
theorem integral_sampled_truncated_projection (p : ℂ[X]) (hn : 0 < p.natDegree)
    (k : ℕ) (hk : 0 < k) (ψ T : ℝ) :
    (∫ θ in Icc (0:ℝ) Real.pi,
      projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ)=
      ∫ z in {z : ℂ | ‖p.eval z‖ ≤ T^p.natDegree},
        ‖p.derivative.eval z/p.eval z‖*
          sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg) := by
  have hm : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ h) :=
    (measurable_sampled_truncated_count p k ψ T).lintegral_prod_right
  have hf : ∀ᵐ θ : ℝ ∂volume.restrict (Icc (0:ℝ) Real.pi),
      (∫⁻ h : ℝ, curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ h)<⊤ :=
    Eventually.of_forall (fun θ => targetDiskLineSlice_projection_lt_top p hn _ θ T)
  unfold projectionLength
  rw [integral_toReal hm.aemeasurable hf]
  have hS : MeasurableSet {z : ℂ | ‖p.eval z‖≤T^p.natDegree} :=
    measurableSet_le (by fun_prop) measurable_const
  have ha := sampling_intersection_area_phase p hn k hk ψ _ hS
  simp only [Measure.restrict_congr_set Ioo_ae_eq_Icc] at ha
  change (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
    curveIntersectionCount (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ h)=_ at ha
  rw [ha]
  symm
  apply integral_eq_lintegral_of_nonneg_ae
  · exact Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _) (sampledSine_nonneg _ _))
  · have hm' : Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
        sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)) := by
      exact (show Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) by fun_prop).mul
        ((continuous_sampledSine k).measurable.comp (by fun_prop))
    exact hm'.aestronglyMeasurable
end EHP
