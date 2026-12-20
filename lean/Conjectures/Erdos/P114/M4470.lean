import Conjectures.Erdos.P114.M0488
noncomputable section
open MeasureTheory Filter Set Polynomial
open scoped ENNReal NNReal
namespace EHP
def rootsAboveHeight {m : ℕ} (ξ : Fin m → ℂ) (θ h : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => h<normalProjection θ (ξ i))).card
theorem rootsAboveHeight_eq_sum {m : ℕ} (ξ : Fin m → ℂ) (θ h : ℝ) :
    (rootsAboveHeight ξ θ h : ℝ≥0∞) =
      ∑ i, if h<normalProjection θ (ξ i) then (1:ℝ≥0∞) else 0 := by
  classical
  simp only [rootsAboveHeight,Finset.sum_boole]
theorem measurable_rootsAboveHeight {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (fun v : ℝ×ℝ => (rootsAboveHeight ξ v.1 v.2 : ℝ≥0∞)) := by
  classical
  simp_rw [rootsAboveHeight_eq_sum]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite
  · unfold normalProjection
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurable_const
  · exact measurable_const
theorem rootsAboveHeight_integral_le {m : ℕ} (ξ : Fin m → ℂ) (H : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      (rootsAboveHeight ξ θ h : ℝ≥0∞)) ≤
        2*∑ i,(‖ξ i‖₊:ℝ≥0∞) := by
  classical
  have hmeas (i : Fin m) : Measurable (fun v : ℝ×ℝ =>
      if v.2<normalProjection v.1 (ξ i) then (1:ℝ≥0∞) else 0) := by
    apply Measurable.ite
    · unfold normalProjection
      exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact measurable_const
    · exact measurable_const
  simp_rw [rootsAboveHeight_eq_sum]
  rw [show (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      ∑ i, if h<normalProjection θ (ξ i) then (1:ℝ≥0∞) else 0) =
      ∑ i, ∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
        if h<normalProjection θ (ξ i) then (1:ℝ≥0∞) else 0 from by
    have hi (θ : ℝ) : (∫⁻ h in Ioo (0:ℝ) H,
        ∑ i, if h<normalProjection θ (ξ i) then (1:ℝ≥0∞) else 0) =
        ∑ i, ∫⁻ h in Ioo (0:ℝ) H,
          if h<normalProjection θ (ξ i) then (1:ℝ≥0∞) else 0 := by
      simpa only [Function.comp_def] using! lintegral_finsetSum
        (μ:=volume.restrict (Ioo (0:ℝ) H)) Finset.univ (fun i _ =>
          (hmeas i).comp (show Measurable (fun h : ℝ => (θ,h)) by fun_prop))
    simp_rw [hi]
    exact lintegral_finsetSum _ (fun i _ => (hmeas i).lintegral_prod_right)]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => lintegral_root_above_height_le (ξ i) H)
def parallelSliceCost {m : ℕ} (F : ℂ[X]) (ξ : Fin m → ℂ) (θ h : ℝ) : ℝ≥0∞ :=
  2*(rootsAboveHeight ξ θ h : ℝ≥0∞)+
    ((F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 θ h)
set_option maxHeartbeats 1000000 in
theorem measurable_parallelSliceCost {m : ℕ} (F : ℂ[X]) (ξ : Fin m → ℂ) :
    Measurable (Function.uncurry (parallelSliceCost F ξ)) := by
  simpa only [Function.comp_def,Function.uncurry,parallelSliceCost] using!
    (measurable_const.mul (measurable_rootsAboveHeight ξ)).add
    (measurable_const.sub ((measurable_polynomialAngularCount F).comp
      (show Measurable (fun v : ℝ×ℝ => (0,v)) by fun_prop)))
set_option maxHeartbeats 1000000 in
theorem parallelSliceCost_integral_le {m : ℕ} (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (ξ : Fin m → ℂ) (H : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      parallelSliceCost F ξ θ h) ≤
        ENNReal.ofReal (2*(2*(∑ i,‖ξ i‖)+lineDeficit F)) := by
  have hJ := measurable_rootsAboveHeight ξ
  have hi (θ : ℝ) : (∫⁻ h in Ioo (0:ℝ) H, parallelSliceCost F ξ θ h) =
      2*(∫⁻ h in Ioo (0:ℝ) H, (rootsAboveHeight ξ θ h:ℝ≥0∞))+
      ∫⁻ h in Ioo (0:ℝ) H, (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 θ h := by
    have hjθ : Measurable (fun h : ℝ => (rootsAboveHeight ξ θ h:ℝ≥0∞)) := by
      simpa only [Function.comp_def] using! hJ.comp
        (show Measurable (fun h : ℝ => (θ,h)) by fun_prop)
    have hkθ : Measurable (fun h : ℝ => (2:ℝ≥0∞)*(rootsAboveHeight ξ θ h:ℝ≥0∞)) :=
      measurable_const.mul hjθ
    unfold parallelSliceCost
    rw [lintegral_add_left hkθ,lintegral_const_mul' _ _ (by norm_num)]
  simp_rw [hi]
  have hjout : Measurable (fun θ : ℝ =>
      ∫⁻ h in Ioo (0:ℝ) H, (rootsAboveHeight ξ θ h:ℝ≥0∞)) := hJ.lintegral_prod_right
  have hkout : Measurable (fun θ : ℝ =>
      (2:ℝ≥0∞)*(∫⁻ h in Ioo (0:ℝ) H, (rootsAboveHeight ξ θ h:ℝ≥0∞))) :=
    measurable_const.mul hjout
  rw [lintegral_add_left hkout,lintegral_const_mul' _ _ (by norm_num)]
  have hle := add_le_add (mul_le_mul_right (rootsAboveHeight_integral_le ξ H) 2)
    (bounded_positive_height_missing_intersections F hF hn H)
  refine hle.trans_eq ?_
  conv_rhs =>
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_add (by positivity) (lineDeficit_nonneg F hF hn),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
  simp only [ENNReal.ofReal_ofNat,ofReal_norm,eNorm_eq_nnNorm]
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  simp only [ENNReal.ofReal_ofNat]
  ring
end EHP
