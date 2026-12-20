import Conjectures.BrownianBuriedPoints.FiniteContact.Paste
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-
SPDX-License-Identifier: Apache-2.0
Gaussian domination adapted from the Goldbach community module
BrownianBuriedPoints.FrozenTargets.WienerSausage (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets
noncomputable section

private lemma gaussianReal_le_smul_volume {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal 0 v ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) • (volume : Measure ℝ) := by
  rw [Measure.le_iff]
  intro s hs
  rw [gaussianReal_apply 0 hv, smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine setLIntegral_mono' hs fun x _ => ?_
  unfold gaussianPDF
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal_def]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
      ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := mul_one _

private lemma gauss2D_shift_le_smul_volume {v : ℝ≥0} (hv : v ≠ 0) (z₀ : ℂ) :
    (gauss2D v).map (fun w : ℂ => z₀ + w) ≤
      ENNReal.ofReal (1 / (2 * Real.pi * (v : ℝ))) • (volume : Measure ℂ) := by
  set c₁ : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc1_sq : c₁ * c₁ = ENNReal.ofReal (1 / (2 * Real.pi * (v : ℝ))) := by
    dsimp only [c₁]
    rw [← ENNReal.ofReal_mul (by positivity), ← sq, inv_pow, Real.sq_sqrt (by positivity), one_div]
  have h1d : gaussianReal 0 v ≤ c₁ • (volume : Measure ℝ) := gaussianReal_le_smul_volume hv
  have h2d : (gaussianReal 0 v).prod (gaussianReal 0 v) ≤
      (c₁ * c₁) • (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.le_iff]
    intro B hB
    rw [Measure.prod_apply hB, smul_apply, smul_eq_mul, Measure.volume_eq_prod,
      Measure.prod_apply hB]
    calc ∫⁻ x : ℝ, gaussianReal 0 v (Prod.mk x ⁻¹' B) ∂(gaussianReal 0 v)
        ≤ ∫⁻ x : ℝ, c₁ * (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂(gaussianReal 0 v) := by
          refine lintegral_mono fun x => ?_
          have h := h1d (Prod.mk x ⁻¹' B)
          simpa [smul_apply, smul_eq_mul] using h
      _ = c₁ * ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂(gaussianReal 0 v) :=
          lintegral_const_mul _ (measurable_measure_prodMk_left hB)
      _ ≤ c₁ * ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂(c₁ • (volume : Measure ℝ)) :=
          mul_le_mul_right (lintegral_mono' h1d le_rfl) c₁
      _ = c₁ * c₁ * ∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' B) ∂volume := by
          rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]
  have hgauss : gauss2D v ≤ ENNReal.ofReal (1 / (2 * Real.pi * (v : ℝ))) • (volume : Measure ℂ) := by
    rw [Measure.le_iff]
    intro s hs
    unfold gauss2D
    rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hs]
    have h := h2d (Complex.measurableEquivRealProd.symm ⁻¹' s)
    rw [smul_apply, smul_eq_mul, hc1_sq] at h
    have hvol : (volume : Measure (ℝ × ℝ)) (Complex.measurableEquivRealProd.symm ⁻¹' s) =
        (volume : Measure ℂ) s := by
      rw [← Measure.map_apply Complex.measurableEquivRealProd.symm.measurable hs,
        Complex.volume_preserving_equiv_real_prod.symm.map_eq]
    rw [hvol] at h
    simpa [smul_apply, smul_eq_mul] using h
  rw [Measure.le_iff]
  intro s hs
  have hm_add : Measurable (fun w : ℂ => z₀ + w) := measurable_const.add measurable_id
  rw [Measure.map_apply hm_add hs]
  have h := hgauss ((fun w : ℂ => z₀ + w) ⁻¹' s)
  have hvol : (volume : Measure ℂ) ((fun w : ℂ => z₀ + w) ⁻¹' s) = (volume : Measure ℂ) s :=
    (measurePreserving_add_left (volume : Measure ℂ) z₀).measure_preimage hs.nullMeasurableSet
  rw [smul_apply, smul_eq_mul, hvol] at h
  simpa [smul_apply, smul_eq_mul] using h

variable {P : Measure F} [IsProbabilityMeasure P]

lemma planar_law (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (t : ℝ≥0) :
    (P.prod P).map (fun f => X f t) = gauss2D t := by
  let e : F → ℝ := fun f => f t
  have hm : Measurable e := (show Continuous e by unfold e; fun_prop).measurable
  have he : (fun f => X f t) = Complex.measurableEquivRealProd.symm ∘ Prod.map e e := by
    funext f
    apply Complex.ext <;> simp [X,e]
  have hl : P.map e = gaussianReal 0 t := (hB.hasLaw_eval t).map_eq
  rw [he,← Measure.map_map Complex.measurableEquivRealProd.symm.measurable
    (hm.prodMap hm),← Measure.map_prod_map _ _ hm hm,hl,gauss2D]

set_option maxHeartbeats 500000 in
lemma gaussian_disk (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {h M : ℝ} (hh : 0 < h) (hm : 0 < M) :
    (P.prod P).real {f | ‖X f (M^4*h^2)‖ ≤ M*h} ≤ 1/(2*M^2) := by
  let v : ℝ≥0 := ⟨M^4*h^2,by positivity⟩
  let D := Metric.closedBall (0:ℂ) (M*h)
  have hv : 0 < (v:ℝ) := by change 0 < M^4*h^2; positivity
  have hv' : v ≠ 0 := (NNReal.coe_pos.mp hv).ne'
  have hd := gauss2D_shift_le_smul_volume hv' 0
  rw [show (fun w : ℂ => 0 + w) = id from funext (fun _ => zero_add _),Measure.map_id] at hd
  have hle := hd D
  have he : {f | ‖X f (M^4*h^2)‖ ≤ M*h} = (fun f => X f v) ⁻¹' D := by
    ext f
    simp [D,v,Metric.mem_closedBall]
    rfl
  rw [Measure.real_def,he,← Measure.map_apply (measurable_X_eval _) Metric.isClosed_closedBall.measurableSet,
    planar_law hB]
  refine (ENNReal.toReal_mono ?_ hle).trans ?_
  · simp only [D,smul_apply,smul_eq_mul,Complex.volume_closedBall]
    finiteness
  simp only [D,smul_apply,smul_eq_mul,Complex.volume_closedBall,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ M*h by positivity), ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ 1 / (2 * Real.pi * (v:ℝ)) by positivity),
    ENNReal.coe_toReal,NNReal.coe_real_pi]
  change 1 / (2 * Real.pi * (M^4*h^2)) * ((M*h)^2 * Real.pi) ≤ _
  exact le_of_eq (by have := Real.pi_pos; field_simp)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
