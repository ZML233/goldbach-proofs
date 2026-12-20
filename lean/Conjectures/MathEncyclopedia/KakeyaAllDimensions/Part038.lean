import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part028
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part029
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part030

noncomputable section WrapFile1493
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dataFirstGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dataFirstSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dataSecondGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dataSecondSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dataThirdGroup : NormedAddCommGroup ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance dataThirdSpace : NormedSpace ℝ ((ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] (ℝ × (EuclideanSpace ℝ (Fin m))) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedTrace_three_derivatives (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (p : (ℝ × (EuclideanSpace ℝ (Fin m)))) (hp : p.1 ≠ 0) :
    let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
    HasFDerivAt S (fderiv ℝ S p) p ∧
      HasFDerivAt (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S) p) p ∧
      HasFDerivAt (fderiv ℝ (fderiv ℝ S)) (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) p) p := by
  dsimp only
  have hs := contDiffAt_regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous p hp
  have hs1 := hs.fderiv_right (m := 2) (by norm_num)
  have hs2 := hs1.fderiv_right (m := 1) (by norm_num)
  exact ⟨(hs.differentiableAt (by simp)).hasFDerivAt,
    (hs1.differentiableAt (by norm_num)).hasFDerivAt,
    (hs2.differentiableAt (by norm_num)).hasFDerivAt⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundaryLiftRegularization (hα : 0 ≤ α) (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ a : BoundaryLiftRegularization (innerSL ℝ e) α,
      a.s = (fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) ∧
      a.b = (fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)) := by
  obtain ⟨C, hC, hb⟩ := exists_regularizedTrace_three_derivative_bound m hα
  let L := normalRegularizationMap e
  let S := fun q : (ℝ × (EuclideanSpace ℝ (Fin m))) ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) q.1 q.2
  let D := fun x ↦ precomposeJet L (fderiv ℝ S (L x))
  let DD := fun x ↦ precomposeSecondJet L (fderiv ℝ (fderiv ℝ S) (L x))
  let DDD := fun x ↦ precomposeThirdJet L (fderiv ℝ (fderiv ℝ (fderiv ℝ S)) (L x))
  have hL : ‖L‖ ≤ 1 := norm_normalRegularizationMap_le e he
  have hder (x : (EuclideanSpace ℝ (Fin m))) (hx : (innerSL ℝ e) x ≠ 0) :=
    regularizedTrace_three_derivatives h (L x) hx
  refine ⟨{
    s := fun x ↦ S (L x)
    b := fun x ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value h (normalProjection e x)
    D := D
    DD := DD
    DDD := DDD
    M := ‖h‖
    H := ‖h‖
    C0 := ‖h‖
    C1 := C * ‖h‖
    C2 := C * ‖h‖
    C3 := C * ‖h‖
    nonneg_M := norm_nonneg h
    nonneg_H := norm_nonneg h
    nonneg_C0 := norm_nonneg h
    nonneg_C1 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C2 := mul_nonneg hC.le (norm_nonneg h)
    nonneg_C3 := mul_nonneg hC.le (norm_nonneg h)
    bounded := fun x ↦ norm_regularizedTrace_le h _ _
    holder := ?_
    error := fun x ↦ norm_regularizedTrace_sub_le hα h _ _
    deriv_s := ?_
    deriv_D := ?_
    deriv_DD := ?_
    bound_D := ?_
    bound_DD := ?_
    bound_DDD := ?_
  }, rfl, rfl⟩
  · intro x y
    have hp : ‖normalProjection e x - normalProjection e y‖ ≤ ‖x - y‖ := by
      change ‖normalProjectionMap e x - normalProjectionMap e y‖ ≤ _
      rw [← map_sub]
      exact norm_normalProjection_le e he (x - y)
    have hhb := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le h (normalProjection e x) (normalProjection e y)
    simp only [Real.norm_eq_abs, dist_eq_norm] at hhb
    exact hhb.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hp hα) (norm_nonneg h))
  · intro x hx
    exact (hder x hx).1.comp x L.hasFDerivAt
  · intro x hx
    exact hasFDerivAt_precomposeFirstJet L (fderiv ℝ S) (fderiv ℝ (fderiv ℝ S)) x
      (hder x hx).2.1
  · intro x hx
    exact hasFDerivAt_precomposeSecondJet L (fderiv ℝ (fderiv ℝ S))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ S))) x (hder x hx).2.2
  · intro x hx
    exact (norm_precomposeJet_apply L hL _).trans (hb h (L x) hx).1
  · intro x hx
    exact (norm_precomposeSecondJet_apply L hL _).trans (hb h (L x) hx).2.1
  · intro x hx
    exact (norm_precomposeThirdJet L hL _).trans (hb h (L x) hx).2.2

end OAI.Analysis.PDE.Schauder
end
end WrapFile1493

noncomputable section WrapFile1495
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance rawFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance rawFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance rawSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance rawSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundaryLiftRegularization_value_eq (e : (EuclideanSpace ℝ (Fin m))) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (a : BoundaryLiftRegularization (innerSL ℝ e) α)
    (ha : a.s = fun x ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) (inner ℝ e x) (normalProjection e x)) :
    a.value = regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) := by
  ext x
  simp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.value, regularizedBoundaryLift, ha]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_regularizedBoundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ContDiff ℝ 2 (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha]
  exact a.contDiff_value hℓ hα hαone

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_regularizedBoundaryLift_hessian_holder (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    ∃ C ≥ 0, ∀ x y,
      ‖fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x -
        fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) y‖ ≤
        C * ‖x - y‖ ^ α := by
  obtain ⟨a, ha, _⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  have hn : 0 ≤ a.holderConstant := by
    dsimp only [OAI.Analysis.PDE.Schauder.BoundaryLiftRegularization.holderConstant]
    have h0 := a.nonneg_C0
    have h1 := a.nonneg_C1
    have h2 := a.nonneg_C2
    have h3 := a.nonneg_C3
    have hH := a.nonneg_H
    positivity
  refine ⟨a.holderConstant, hn, ?_⟩
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  exact a.second_holder hℓ hα hαone

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_fderiv_regularizedBoundaryLift_boundary (hα : 0 < α)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m)))
    (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  obtain ⟨a, ha, hb⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  change liftSecondJet (innerSL ℝ e) a.s a.D a.DD x = _
  rw [liftSecondJet_boundary _ _ _ _ hx]
  have hs := eq_boundary_of_scale_error (innerSL ℝ e) a.s a.b hα a.error hx
  rw [hs, hb]
  simp only [normalProjection, hx, zero_smul, sub_zero]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1495

noncomputable section WrapFile0498
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kernelProfile_eq_inv_pow (d : ℕ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.kernelProfile d x = ((1 + ‖x‖ ^ 2) ^ (d + 3))⁻¹ := by
  unfold OAI.Analysis.Calculus.Current.kernelProfile
  have he : -(2 * ((d : ℝ) + 1) + 4) / 2 = -((d + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [he, Real.rpow_neg (by positivity), Real.rpow_natCast]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_order_kernel_le_smoothing {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) {b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (hb : ContDiff ℝ (2 * (d + 3) : ℕ) b) (hs : tsupport b ⊆ S)
    {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ j ≤ 2 * (d + 3), ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B)
    {h : ℝ} (hh : 0 < h) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖scaledInverseKernel b h x‖ ≤
      ((2 ^ (2 * (d + 3)) * (1 + 2 ^ (2 * (d + 3)) * (2 * (d + 3) + 1)) *
        volume.real S) / OAI.Analysis.Calculus.Current.kernelConstant d) * B * OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  have hbound := finite_order_scaled_kernel_bracket hS hb hs hB hderiv hh x
  have he : (1 + ‖h⁻¹ • x‖ ^ 2) ^ (-((d + 3 : ℕ) : ℝ)) =
      OAI.Analysis.Calculus.Current.kernelProfile d (h⁻¹ • x) := by
    rw [kernelProfile_eq_inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [he] at hbound
  simp only [OAI.Analysis.Calculus.Current.SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin] at hbound
  convert hbound using 1
  unfold OAI.Analysis.Calculus.Current.smoothingKernel
  field_simp [ne_of_gt (OAI.Analysis.Calculus.Current.kernelConstant_pos d)]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_add_norm_sq_le_of_dist_le_one {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} (hxy : ‖x - y‖ ≤ 1) :
    1 + ‖x‖ ^ 2 ≤ 3 * (1 + ‖y‖ ^ 2) := by
  have hn : ‖x‖ ≤ ‖y‖ + 1 := by
    have ht := norm_add_le (x - y) y
    simpa only [sub_add_cancel] using ht.trans (by linarith)
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  nlinarith [sq_nonneg (‖y‖ - 1)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kernelProfile_comparable {d : ℕ} {x y : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hxy : ‖x - y‖ ≤ 1) :
    OAI.Analysis.Calculus.Current.kernelProfile d x ≤ 3 ^ (d + 3) * OAI.Analysis.Calculus.Current.kernelProfile d y := by
  rw [kernelProfile_eq_inv_pow, kernelProfile_eq_inv_pow]
  have h := one_add_norm_sq_le_of_dist_le_one
    (x := y) (y := x) (by simpa only [norm_sub_rev] using hxy)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖y‖ ^ 2) h (d + 3)
  rw [mul_pow] at hp
  rw [← one_div, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingKernel_comparable {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x y : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxy : ‖x - y‖ ≤ h) :
    OAI.Analysis.Calculus.Current.smoothingKernel d h x ≤ 3 ^ (d + 3) * OAI.Analysis.Calculus.Current.smoothingKernel d h y := by
  have hscaled : ‖h⁻¹ • x - h⁻¹ • y‖ ≤ 1 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    exact (inv_mul_le_iff₀ hh).2 (by simpa using hxy)
  have hp := mul_le_mul_of_nonneg_left (kernelProfile_comparable hscaled)
    (mul_nonneg (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le (inv_nonneg.mpr (pow_nonneg hh.le (d + 1))))
  simpa only [OAI.Analysis.Calculus.Current.smoothingKernel, mul_assoc, mul_left_comm, mul_comm] using hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J f : α → ℝ} (hJ : ∀ x, 0 ≤ J x) (hiJ : Integrable J μ)
    (hmass : ∫ x, J x ∂μ = 1)
    (hif : Integrable (fun x => J x * f x) μ)
    (hif2 : Integrable (fun x => J x * (f x) ^ 2) μ) :
    (∫ x, J x * f x ∂μ) ^ 2 ≤ ∫ x, J x * (f x) ^ 2 ∂μ := by
  let m := ∫ x, J x * f x ∂μ
  have he (x : α) : J x * (f x - m) ^ 2 =
      J x * (f x) ^ 2 - (2 * m) * (J x * f x) + m ^ 2 * J x := by ring
  have hn : 0 ≤ ∫ x, J x * (f x - m) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hJ x) (sq_nonneg _)
  simp_rw [he] at hn
  have hadd := integral_add (hif2.sub (hif.const_mul (2 * m))) (hiJ.const_mul (m ^ 2))
  have hsub := integral_sub hif2 (hif.const_mul (2 * m))
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const_mul, hmass] at hn
  change m ^ 2 ≤ _
  change 0 ≤ (∫ x, J x * f x ^ 2 ∂μ) - (2 * m) * m + m ^ 2 * 1 at hn
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pointwise_recovery_of_probability_majorant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : α → ℝ} {k f : α → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hJ : ∀ x, 0 ≤ J x) (hiJ : Integrable J μ)
    (hmass : ∫ x, J x ∂μ = 1)
    (hif : Integrable (fun x => J x * ‖f x‖) μ)
    (hif2 : Integrable (fun x => J x * ‖f x‖ ^ 2) μ)
    (hk : ∀ x, ‖k x‖ ≤ C * J x) :
    ‖∫ x, k x * f x ∂μ‖ ≤ C * Real.sqrt (∫ x, J x * ‖f x‖ ^ 2 ∂μ) := by
  have hnorm : (∫ x, ‖k x * f x‖ ∂μ) ≤ C * ∫ x, J x * ‖f x‖ ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
      (hif.const_mul C)
    exact Filter.Eventually.of_forall fun x => by
      change ‖k x * f x‖ ≤ C * (J x * ‖f x‖)
      rw [norm_mul]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hk x) (norm_nonneg (f x))
  have hs := weighted_integral_sq_le hJ hiJ hmass hif hif2
  have hfirst : 0 ≤ ∫ x, J x * ‖f x‖ ∂μ := integral_nonneg fun x => mul_nonneg (hJ x) (norm_nonneg _)
  have hsecond : 0 ≤ ∫ x, J x * ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => mul_nonneg (hJ x) (sq_nonneg _)
  exact (norm_integral_le_integral_norm _).trans (hnorm.trans
    (mul_le_mul_of_nonneg_left ((Real.le_sqrt hfirst hsecond).2 hs) hC))

end OAI.Analysis.PDE.Concentration
end WrapFile0498

noncomputable section WrapFile0499
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def spatialIntegerLattice (d : ℕ) : Submodule ℤ (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Option (Fin d)) ℝ).toBasis)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance (d : ℕ) : DiscreteTopology (spatialIntegerLattice d) := by
  unfold spatialIntegerLattice
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance (d : ℕ) : IsZLattice ℝ (spatialIntegerLattice d) := by
  unfold spatialIntegerLattice
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_spatial_lattice_weight (d N : ℕ) (hN : d + 1 < N) :
    Summable (fun k : spatialIntegerLattice d => ((1 + ‖k‖) ^ N)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : spatialIntegerLattice d) (1 : ℝ)) :=
    (hasSum_single 0 (by intro k hk; simp [hk])).summable
  have hdim : Module.finrank ℤ (spatialIntegerLattice d) = d + 1 := by
    rw [ZLattice.rank ℝ]
    simp [OAI.Analysis.Calculus.Current.SpatialSpace]
  have hs := hs0.add (ZLattice.summable_norm_pow_inv (spatialIntegerLattice d) N (hdim ▸ hN))
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
    exact le_add_of_nonneg_right (pow_nonneg (by simp) N)
  · simp only [Pi.single_eq_of_ne hk, zero_add]
    simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖k‖) ^ N)
      (pow_pos (norm_pos_iff.mpr hk) N)).mpr
      (pow_le_pow_left₀ (norm_nonneg k) (by linarith [norm_nonneg k]) N)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_bracket_bound {s r D : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (h : 1 + s ≤ D * (1 + r)) (m : ℕ) :
    (1 + s) ^ (2 * m) * ((1 + r ^ 2) ^ m)⁻¹ ≤ D ^ (2 * m) * 2 ^ m := by
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s) h (2 * m)
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + r) ^ 2)
    (show (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) by nlinarith [sq_nonneg (r - 1)]) m
  rw [← pow_mul, mul_pow] at hq
  rw [mul_pow] at hp
  have hb := hp.trans (mul_le_mul_of_nonneg_left hq (pow_nonneg hD _))
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_lattice_scaled_norm_bound {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : spatialIntegerLattice d) :
    1 + ‖k‖ ≤ ((1 + ‖x‖) * (1 + h)) *
      (1 + ‖h⁻¹ • (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) := by
  let z := x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d)
  let r := ‖h⁻¹ • z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hnorm : ‖k‖ ≤ ‖z‖ + ‖x‖ := by
    have ht := norm_sub_le z x
    have he : z - x = (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d) := by dsimp [z]; abel
    rw [he, norm_smul, Real.norm_eq_abs] at ht
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] at ht
    have hk := norm_nonneg k
    change 100 * ‖k‖ ≤ ‖z‖ + ‖x‖ at ht
    linarith
  have hscale : ‖z‖ = h * r := by
    dsimp [r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    field_simp
  rw [hscale] at hnorm
  change 1 + ‖k‖ ≤ (1 + ‖x‖) * (1 + h) * (1 + r)
  calc
    _ ≤ 1 + ‖x‖ + h * r := by linarith
    _ ≤ (1 + ‖x‖ + h * r) +
        (h + r + ‖x‖ * h + ‖x‖ * r + ‖x‖ * h * r) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothing_translates_weight_bound {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : spatialIntegerLattice d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d)) ≤
      (OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ *
        ((1 + ‖x‖) * (1 + h)) ^ (2 * (d + 3)) * 2 ^ (d + 3)) *
      ((1 + ‖k‖) ^ (2 * (d + 3)))⁻¹ := by
  have hD : 0 ≤ (1 + ‖x‖) * (1 + h) := by positivity
  have hb := weighted_bracket_bound (norm_nonneg k) (norm_nonneg _) hD
    (spatial_lattice_scaled_norm_bound hh x k) (d + 3)
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le (inv_nonneg.mpr (pow_nonneg hh.le (d + 1))))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [OAI.Analysis.Calculus.Current.smoothingKernel, kernelProfile_eq_inv_pow,
    mul_assoc, mul_left_comm, mul_comm] using hmul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_smoothing_translates {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Summable (fun k : spatialIntegerLattice d =>
      OAI.Analysis.Calculus.Current.smoothingKernel d h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))) := by
  let C := OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ *
    ((1 + ‖x‖) * (1 + h)) ^ (2 * (d + 3)) * 2 ^ (d + 3)
  exact ((summable_spatial_lattice_weight d (2 * (d + 3)) (by omega)).mul_left C).of_nonneg_of_le
    (fun k => (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le) (smoothing_translates_weight_bound hh x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicSmoothingKernel (d : ℕ) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  ∑' k : spatialIntegerLattice d, OAI.Analysis.Calculus.Current.smoothingKernel d h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicSmoothingKernel_nonneg {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : 0 ≤ periodicSmoothingKernel d h x :=
  tsum_nonneg fun _ => (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicSmoothingKernel_comparable {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x y : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxy : ‖x - y‖ ≤ h) :
    periodicSmoothingKernel d h x ≤ 3 ^ (d + 3) * periodicSmoothingKernel d h y := by
  unfold periodicSmoothingKernel
  rw [← tsum_mul_left]
  apply (summable_smoothing_translates hh x).tsum_le_tsum
    (fun k => smoothingKernel_comparable hh (by simpa only [add_sub_add_right_eq_sub] using hxy))
    ((summable_smoothing_translates hh y).mul_left _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodized_kernel_le_smoothing {d : ℕ} {h : ℝ} (hh : 0 < h)
    {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (_ : 0 ≤ C)
    (hK : ∀ x, ‖K x‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h x) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Summable (fun k : spatialIntegerLattice d => ‖K (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) ∧
    ‖∑' k : spatialIntegerLattice d, K (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖ ≤
      C * periodicSmoothingKernel d h x := by
  have hs := ((summable_smoothing_translates hh x).mul_left C).of_nonneg_of_le
    (fun k : spatialIntegerLattice d => norm_nonneg (K (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))))
    (fun k => hK _)
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  unfold periodicSmoothingKernel
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (fun k => hK _) ((summable_smoothing_translates hh x).mul_left C)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_order_periodized_kernel {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (B h : ℝ),
      ContDiff ℝ (2 * (d + 3) : ℕ) b → tsupport b ⊆ S → 0 ≤ B →
      (∀ j ≤ 2 * (d + 3), ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B) → 0 < h →
      ∀ x : OAI.Analysis.Calculus.Current.SpatialSpace d,
        Summable (fun k : spatialIntegerLattice d =>
          ‖scaledInverseKernel b h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) ∧
        ‖∑' k : spatialIntegerLattice d,
          scaledInverseKernel b h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖ ≤
          C * B * periodicSmoothingKernel d h x := by
  let C := (2 ^ (2 * (d + 3)) * (1 + 2 ^ (2 * (d + 3)) *
    (2 * (d + 3) + 1)) * volume.real S) / OAI.Analysis.Calculus.Current.kernelConstant d
  have hC : 0 ≤ C := by dsimp [C]; exact div_nonneg (by positivity) (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le
  refine ⟨C, hC, ?_⟩
  intro b B h hb hs hB hderiv hh x
  exact periodized_kernel_le_smoothing hh (mul_nonneg hC hB)
    (finite_order_kernel_le_smoothing hS hb hs hB hderiv hh) x

end OAI.Analysis.PDE.Concentration
end WrapFile0499

noncomputable section WrapFile0501
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kernelProfile_enlarged_scale {d : ℕ} {c : ℝ} (hc : 1 ≤ c) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • x) ≤ c ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.kernelProfile d x := by
  have hcpos : 0 < c := by linarith
  have hn : ‖x‖ = c * ‖c⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
    field_simp
  have hs : 1 + ‖x‖ ^ 2 ≤ c ^ 2 * (1 + ‖c⁻¹ • x‖ ^ 2) := by
    rw [hn]
    nlinarith [sq_nonneg (c - 1)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖ ^ 2) hs (d + 3)
  rw [mul_pow, ← pow_mul] at hp
  rw [kernelProfile_eq_inv_pow, kernelProfile_eq_inv_pow,
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul] using hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingKernel_enlarged_scale {d : ℕ} {c h : ℝ} (hc : 1 ≤ c) (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d (c * h) x ≤ c ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  have hcpos : 0 < c := by linarith
  have hcInv : (c ^ (d + 1))⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hc)
  have hp := kernelProfile_enlarged_scale hc (h⁻¹ • x)
  have hnorm : (c * h)⁻¹ • x = c⁻¹ • (h⁻¹ • x) := by
    rw [smul_smul, mul_inv_rev, mul_comm]
  unfold OAI.Analysis.Calculus.Current.smoothingKernel
  rw [mul_pow, mul_inv_rev, hnorm]
  have hK : 0 ≤ OAI.Analysis.Calculus.Current.kernelConstant d := (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le
  calc
    _ ≤ OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ * OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • (h⁻¹ • x)) := by
      have hz : 0 ≤ OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • (h⁻¹ • x)) := (OAI.Analysis.Calculus.Current.kernelProfile_pos d _).le
      nlinarith [mul_le_mul_of_nonneg_left hcInv
        (show 0 ≤ OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ * OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • (h⁻¹ • x)) by positivity)]
    _ ≤ OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ * (c ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.kernelProfile d (h⁻¹ • x)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingKernel_two_pi {d : ℕ} {h : ℝ} (hh : 0 < h) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d (2 * Real.pi * h) x ≤
      (2 * Real.pi) ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.smoothingKernel d h x :=
  smoothingKernel_enlarged_scale (by linarith [Real.pi_gt_three]) hh x

end OAI.Analysis.PDE.Concentration
end
end WrapFile0501

noncomputable section WrapFile0502
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingKernel_rotation {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d h (R x) = OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  simp only [OAI.Analysis.Calculus.Current.smoothingKernel, OAI.Analysis.Calculus.Current.kernelProfile, norm_smul, R.norm_map]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def rotatedPeriodicSmoothingKernel {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  periodicSmoothingKernel d h (R.symm x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rotated_periodized_kernel_le_smoothing {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {h : ℝ} (hh : 0 < h)
    {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ x, ‖K x‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h x) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Summable (fun k : spatialIntegerLattice d => ‖K (x + (100 : ℝ) • R (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) ∧
    ‖∑' k : spatialIntegerLattice d, K (x + (100 : ℝ) • R (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖ ≤
      C * rotatedPeriodicSmoothingKernel R h x := by
  have hb : ∀ y, ‖K (R y)‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y := by
    intro y
    simpa only [smoothingKernel_rotation R] using hK (R y)
  have hh := periodized_kernel_le_smoothing hh hC hb (R.symm x)
  simpa only [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply,
    rotatedPeriodicSmoothingKernel] using hh

end OAI.Analysis.PDE.Concentration
end
end WrapFile0502

noncomputable section WrapFile0504
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def smoothedSquare {d : ℕ} (h : ℝ) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_smoothed_norm {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Integrable (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖) := by
  apply ((OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x).mul_bdd
    hf.norm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by simpa using hb y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_smoothed_square {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Integrable (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2) := by
  apply ((OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x).mul_bdd
    (c := A ^ 2) (hf.norm.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f y‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (hb y) 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothedSquare_nonneg {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : 0 ≤ smoothedSquare h f x :=
  integral_nonneg fun _ => mul_nonneg (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le (sq_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothedSquare_comparable {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) {x x' : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxx' : ‖x - x'‖ ≤ h) :
    smoothedSquare h f x ≤ 3 ^ (d + 3) * smoothedSquare h f x' := by
  unfold smoothedSquare
  rw [← integral_const_mul]
  apply integral_mono (integrable_smoothed_square hh hf hb x)
    ((integrable_smoothed_square hh hf hb x').const_mul _)
  intro y
  have h := smoothingKernel_comparable hh (x := x - y) (y := x' - y)
    (by simpa only [sub_sub_sub_cancel_right] using hxx')
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖f y‖)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolution_sq_le_smoothedSquare {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ y, ‖K y‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖∫ y, K (x - y) * f y‖ ^ 2 ≤ C ^ 2 * smoothedSquare h f x := by
  have hmass : ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) = 1 := by
    rw [integral_sub_left_eq_self, OAI.Analysis.Calculus.Current.integral_smoothingKernel d h hh]
  have hp := pointwise_recovery_of_probability_majorant hC
    (fun y => (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh (x - y)).le)
    ((OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x) hmass
    (integrable_smoothed_norm hh hf hb x) (integrable_smoothed_square hh hf hb x)
    (fun y => hK (x - y))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow] at hs
  change _ ≤ C ^ 2 * Real.sqrt (smoothedSquare h f x) ^ 2 at hs
  rw [Real.sq_sqrt (smoothedSquare_nonneg hh f x)] at hs
  exact hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolution_sq_le_nearby_smoothedSquare {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ y, ‖K y‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y)
    {x x' : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxx' : ‖x - x'‖ ≤ h) :
    ‖∫ y, K (x - y) * f y‖ ^ 2 ≤
      C ^ 2 * 3 ^ (d + 3) * smoothedSquare h f x' := by
  have hm := mul_le_mul_of_nonneg_left
    (smoothedSquare_comparable hh hf hb hxx') (sq_nonneg C)
  exact (convolution_sq_le_smoothedSquare hh hf hb hC hK x).trans
    (by simpa only [mul_assoc] using hm)

end OAI.Analysis.PDE.Concentration
end WrapFile0504

noncomputable section WrapFile0367
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def nullSpatialShift {d : ℕ} (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.Calculus.Current.Index d → ℝ
  | none => -x none / Real.sqrt 2
  | some none => -x none / Real.sqrt 2
  | some (some i) => -x (some i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_nullSpatialShift (d : ℕ) : Continuous (nullSpatialShift (d := d)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => dsimp only [nullSpatialShift]; fun_prop
  | some i => cases i <;> dsimp only [nullSpatialShift] <;> fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialCubeVector {d : ℕ} (t : OAI.Analysis.Calculus.Current.SpatialCube d) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm (fun i => (t i : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_spatialCubeVector (d : ℕ) : Continuous (spatialCubeVector (d := d)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous.comp
  exact continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeKernelMeasure {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h : ℝ) : Measure (OAI.Analysis.Calculus.Current.SpatialCube d) :=
  (OAI.Analysis.Calculus.Current.sourceKernelMeasure d h).map (fun x => OAI.Analysis.Calculus.Current.wrapSpatial d (R.symm x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeKernelMeasure_isProbability {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (latticeKernelMeasure R h) := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  exact (Measure.isProbabilityMeasure_map_iff
    ((OAI.Analysis.Calculus.Current.measurable_wrapSpatial d).comp R.symm.continuous.measurable).aemeasurable).mpr inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeCubeShift {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (t : OAI.Analysis.Calculus.Current.SpatialCube d) : OAI.Analysis.Calculus.Current.Index d → ℝ :=
  nullSpatialShift (R (spatialCubeVector t))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_latticeCubeShift {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Continuous (latticeCubeShift R) :=
  (continuous_nullSpatialShift d).comp (R.continuous.comp (continuous_spatialCubeVector d))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCubeShift_time_zero {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (t : OAI.Analysis.Calculus.Current.SpatialCube d) : latticeCubeShift R t none - latticeCubeShift R t (some none) = 0 := by
  simp [latticeCubeShift, nullSpatialShift]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeKernelMeasure_refl (d : ℕ) (h : ℝ) :
    latticeKernelMeasure (ContinuousLinearEquiv.refl ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d)) h =
      OAI.Analysis.Calculus.Current.periodizedKernelMeasure d h := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeCubeShift_refl (d : ℕ) :
    latticeCubeShift (ContinuousLinearEquiv.refl ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d)) = OAI.Analysis.Calculus.Current.cubeSpatialShift := by
  funext t i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

variable {d : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousENorm (Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeRegularizedCurrent (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) :=
  OAI.Analysis.Calculus.Current.regularizedCurrent (latticeKernelMeasure R h) (latticeCubeShift R) h a κ cR cI v x z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_refl (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    latticeRegularizedCurrent (ContinuousLinearEquiv.refl ℝ (OAI.Analysis.Calculus.Current.SpatialSpace d)) h a κ cR cI v x z =
      OAI.Analysis.Calculus.Current.sourceRegularizedCurrent h a κ cR cI v x z := by
  simp only [latticeRegularizedCurrent, latticeKernelMeasure_refl, latticeCubeShift_refl,
    OAI.Analysis.Calculus.Current.sourceRegularizedCurrent]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_latticeWave_translates (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    Integrable (fun t => OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x + latticeCubeShift R t) z)
      (latticeKernelMeasure R h) := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.integrable_waveCurrent_translate _ _ (continuous_latticeCubeShift R) κ cR cI v x z hY

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_contDiffAt (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.contDiffAt_regularizedCurrent _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_divergence_zero (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : OAI.Analysis.Calculus.Current.Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q
      (OAI.Analysis.Calculus.Current.currentDirection p)) b = 0 := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.regularizedCurrent_divergence_zero _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_isHermitian (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    (latticeRegularizedCurrent R h a κ cR cI v x z).IsHermitian :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_isHermitian _ _ h a κ cR cI v x z
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_posSemidef (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    (OAI.OLinearAlgebra.Moore.complexify (latticeRegularizedCurrent R h a κ cR cI v x z)).PosSemidef :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_posSemidef _ _ h a κ cR cI v x z hh.le hY
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_time_pos (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) :
    0 < OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v x z) :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_time_pos _ _ h a κ cR cI v x z hh ha hY hr
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_background_mul (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    OAI.Analysis.Calculus.Current.backgroundHessian z * latticeRegularizedCurrent R h a κ cR cI v x z = 0 :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_background_mul _ _ h a κ cR cI v x z ha hY
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0367

noncomputable section WrapFile0368
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseArgument_add {d : ℕ} (L x y : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseArgument L (x + y) = OAI.Analysis.Calculus.Current.phaseArgument L x + OAI.Analysis.Calculus.Current.phaseArgument L y := by
  simp [OAI.Analysis.Calculus.Current.phaseArgument, mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseComplex_periodic_of_integer_phase {d : ℕ}
    (cR cI : ℝ) (L w : OAI.Analysis.Calculus.Current.Index d → ℝ) (k : ℤ)
    (hw : OAI.Analysis.Calculus.Current.phaseArgument L w = (k : ℝ) * (2 * Real.pi)) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI L (x + w) = OAI.Analysis.Calculus.Current.phaseComplex cR cI L x := by
  simp only [OAI.Analysis.Calculus.Current.phaseComplex, OAI.Analysis.Calculus.Current.phaseF, OAI.Analysis.Calculus.Current.phaseG, phaseArgument_add, hw,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedModeAmplitude_periodic {d : ℕ} (κ cR cI : ℝ)
    (v : Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ) (k : ℤ)
    (hw : OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.normalizedModeAmplitude κ cR cI v (x + w) z = OAI.Analysis.Calculus.Current.normalizedModeAmplitude κ cR cI v x z := by
  unfold OAI.Analysis.Calculus.Current.normalizedModeAmplitude OAI.Analysis.Calculus.Current.modeAmplitude
  rw [phaseComplex_periodic_of_integer_phase _ _ _ _ k hw]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_periodic_of_integer_phases {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x + w) z = OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v x z := by
  have hm (j : ι) : OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) (x + w) z =
      OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z := by
    obtain ⟨k, hk⟩ := hw j
    exact normalizedModeAmplitude_periodic _ _ _ _ _ k hk _ _
  simp only [OAI.Analysis.Calculus.Current.waveCurrent, hm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedCurrent_periodic_of_integer_phases {d : ℕ} {ι α : Type*}
    [Fintype ι] [MeasurableSpace α] (μ : Measure α) (shift : α → OAI.Analysis.Calculus.Current.Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.regularizedCurrent μ shift h a κ cR cI v (x + w) z =
      OAI.Analysis.Calculus.Current.regularizedCurrent μ shift h a κ cR cI v x z := by
  have he : OAI.Analysis.Calculus.Current.averagedWaveCurrent μ shift κ cR cI v (x + w) z =
      OAI.Analysis.Calculus.Current.averagedWaveCurrent μ shift κ cR cI v x z := by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show x + w + shift t = (x + shift t) + w by abel]
    exact waveCurrent_periodic_of_integer_phases κ cR cI v w hw _ z
  simp only [OAI.Analysis.Calculus.Current.regularizedCurrent, OAI.Analysis.Calculus.Current.cutoffCurrent, he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeRegularizedCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    latticeRegularizedCurrent R h a κ cR cI v (x + w) z =
      latticeRegularizedCurrent R h a κ cR cI v x z :=
  regularizedCurrent_periodic_of_integer_phases _ _ h a κ cR cI v w hw x z

end OAI.Analysis.PDE.Concentration
end
end WrapFile0368

noncomputable section WrapFile0491
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeIntegerVector {d : ℕ} (k : Option (Fin d) → ℤ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm (fun i => (k i : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeWrap {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d := R (spatialCubeVector (OAI.Analysis.Calculus.Current.wrapSpatial d (R.symm x)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeWrap_add_integer {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    latticeWrap R x + (100 : ℝ) • R (latticeIntegerVector (fun i => ⌊R.symm x i / 100⌋)) = x := by
  apply R.symm.injective
  simp only [map_add, map_smul, latticeWrap, ContinuousLinearEquiv.symm_apply_apply]
  ext i
  change 100 * Int.fract (R.symm x i / 100) + 100 * (⌊R.symm x i / 100⌋ : ℝ) = R.symm x i
  rw [Int.fract]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeWrap_periodic_value {d : ℕ} {F : Type*}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → F)
    (hp : ∀ x k, f (x + (100 : ℝ) • R (latticeIntegerVector k)) = f x)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : f (latticeWrap R x) = f x := by
  calc
    _ = f (latticeWrap R x + (100 : ℝ) • R (latticeIntegerVector
        (fun i => ⌊R.symm x i / 100⌋))) := (hp _ _).symm
    _ = f x := congrArg f (latticeWrap_add_integer R x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_latticeKernel_unwrap {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → F) (hf : Continuous f)
    (hp : ∀ x k, f (x + (100 : ℝ) • R (latticeIntegerVector k)) = f x) :
    (∫ t, f (R (spatialCubeVector t)) ∂latticeKernelMeasure R h) =
      ∫ x, f x ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h := by
  calc
    _ = ∫ x, f (latticeWrap R x) ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h := by
      simpa only [latticeKernelMeasure, latticeWrap, Function.comp_apply] using!
        integral_map (μ := OAI.Analysis.Calculus.Current.sourceKernelMeasure d h)
          (((OAI.Analysis.Calculus.Current.measurable_wrapSpatial d).comp R.symm.continuous.measurable).aemeasurable)
          ((hf.comp (R.continuous.comp (continuous_spatialCubeVector d))).aestronglyMeasurable)
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (latticeWrap_periodic_value R f hp))

end OAI.Analysis.PDE.Concentration
end
end WrapFile0491

noncomputable section WrapFile0509
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeIntegerVector_neg {d : ℕ} (k : Option (Fin d) → ℤ) :
    latticeIntegerVector (-k) = -latticeIntegerVector k := by
  ext i
  simp [latticeIntegerVector]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sourceKernelMeasure {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ) (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → F) :
    (∫ x, f x ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h) = ∫ x, OAI.Analysis.Calculus.Current.smoothingKernel d h x • f x := by
  have hc : Continuous (OAI.Analysis.Calculus.Current.smoothingKernel d h) := by
    unfold OAI.Analysis.Calculus.Current.smoothingKernel
    exact continuous_const.mul ((OAI.Analysis.Calculus.Current.continuous_kernelProfile d).comp
      (show Continuous (fun x : OAI.Analysis.Calculus.Current.SpatialSpace d => h⁻¹ • x) by fun_prop))
  rw [OAI.Analysis.Calculus.Current.sourceKernelMeasure, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh x).le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_latticeKernel_square {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (hf : Continuous f)
    (hp : ∀ x k, f (x + (100 : ℝ) • R (latticeIntegerVector k)) = f x)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (∫ t, ‖f (x - R (spatialCubeVector t))‖ ^ 2 ∂latticeKernelMeasure R h) =
      smoothedSquare h f x := by
  have hg : Continuous (fun y => ‖f (x - y)‖ ^ 2) := by fun_prop
  have hpg : ∀ y k,
      ‖f (x - (y + (100 : ℝ) • R (latticeIntegerVector k)))‖ ^ 2 = ‖f (x - y)‖ ^ 2 := by
    intro y k
    have he : x - (y + (100 : ℝ) • R (latticeIntegerVector k)) =
        (x - y) + (100 : ℝ) • R (latticeIntegerVector (-k)) := by
      rw [latticeIntegerVector_neg, map_neg, smul_neg]
      abel
    rw [he, hp]
  rw [integral_latticeKernel_unwrap R h _ hg hpg, integral_sourceKernelMeasure h hh]
  change (∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2) =
    ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2) volume x).symm

end OAI.Analysis.PDE.Concentration
end
end WrapFile0509

noncomputable section WrapFile0495
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def movingEmbedAddHom (e : ℂ) : ℂ →+ Quaternion ℝ where
  toFun := OAI.Analysis.Calculus.Current.movingEmbed e
  map_zero' := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi]
  map_add' c d := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem movingEmbed_sum {ι : Type*} (e : ℂ) (s : Finset ι) (c : ι → ℂ) :
    OAI.Analysis.Calculus.Current.movingEmbed e (∑ j ∈ s, c j) = ∑ j ∈ s, OAI.Analysis.Calculus.Current.movingEmbed e (c j) :=
  map_sum (movingEmbedAddHom e) c s

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexK_mul_movingEmbed (e w c : ℂ) :
    OAI.Analysis.Calculus.Current.complexK w * OAI.Analysis.Calculus.Current.movingEmbed e c =
      OAI.Analysis.Calculus.Current.movingEmbed e ((w.re : ℂ) * c) +
        OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e ((w.im : ℂ) * c) := by
  ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moving_planes_norm_sq (e c d : ℂ) (he : Complex.normSq e = 1) :
    ‖OAI.Analysis.Calculus.Current.movingEmbed e c + OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e d‖ ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  have hs : Quaternion.normSq (OAI.Analysis.Calculus.Current.movingEmbed e c + OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e d) =
      Complex.normSq c + Complex.normSq d := by
    simp only [Complex.normSq_apply] at he
    simp [Quaternion.normSq_def', OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi, Complex.normSq_apply]
    nlinarith [congrArg (fun t : ℝ => t * c.im ^ 2) he,
      congrArg (fun t : ℝ => t * d.im ^ 2) he]
  simpa only [Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq, ← pow_two] using hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_current_complex_decomposition {ι : Type*} [Fintype ι]
    (e : ℂ) (w c : ι → ℂ) :
    (∑ j, OAI.Analysis.Calculus.Current.complexK (w j) * star (OAI.Analysis.Calculus.Current.movingEmbed e (c j))) =
      OAI.Analysis.Calculus.Current.movingEmbed e (star (∑ j, ((w j).re : ℂ) * c j)) +
        OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e (star (∑ j, ((w j).im : ℂ) * c j)) := by
  simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, OAI.Analysis.Calculus.Current.movingEmbed_star,
    movingEmbed_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact complexK_mul_movingEmbed e (w j) (star (c j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_current_norm_sq {ι : Type*} [Fintype ι]
    (e : ℂ) (w c : ι → ℂ) (he : Complex.normSq e = 1) :
    ‖∑ j, OAI.Analysis.Calculus.Current.complexK (w j) * star (OAI.Analysis.Calculus.Current.movingEmbed e (c j))‖ ^ 2 =
      ‖∑ j, ((w j).re : ℂ) * c j‖ ^ 2 + ‖∑ j, ((w j).im : ℂ) * c j‖ ^ 2 := by
  rw [finite_current_complex_decomposition, moving_planes_norm_sq _ _ _ he]
  simp only [norm_star]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def currentTimeFactor {d : ℕ} (W v : Fin d → ℂ) : ℂ :=
  (1 + (∑ i, W i * v i) / 2) / (Real.sqrt 2 : ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def currentTimeColumn {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → Quaternion ℝ) : Quaternion ℝ :=
  (Real.sqrt 2)⁻¹ • (OAI.Analysis.Calculus.Current.currentColumn W v a none - OAI.Analysis.Calculus.Current.currentColumn W v a (some none))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem currentTimeColumn_eq_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → Quaternion ℝ) :
    currentTimeColumn W v a = ∑ j, OAI.Analysis.Calculus.Current.complexK (currentTimeFactor W (v j)) * star (a j) := by
  unfold currentTimeColumn OAI.Analysis.Calculus.Current.currentColumn
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul, ← smul_mul_assoc]
  congr 1
  have hi : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ext <;> simp [currentTimeFactor, OAI.Analysis.Calculus.Current.tangentVector, OAI.Analysis.Calculus.Current.complexK, div_eq_mul_inv,
    Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal, hi] <;> ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def currentModeScalar {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  (((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
    Real.exp (-κ * ‖z none‖ / 2 * OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v) : ℝ) : ℂ) *
    OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrentTime_norm_sq {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    ‖currentTimeColumn (OAI.Analysis.Calculus.Current.ratio z) (fun j i => (v j i : ℂ))
        (fun j => OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)‖ ^ 2 =
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).re : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 +
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).im : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 := by
  rw [currentTimeColumn_eq_sum]
  simp_rw [OAI.Analysis.Calculus.Current.normalizedModeAmplitude_formula _ _ _ (hκ _) _ _ _ hY]
  exact finite_current_norm_sq _ _ _ (OAI.Analysis.Calculus.Current.movingUnit_normSq z hY)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_outer {d : ℕ} (u : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Quaternion.outer u) =
      ‖(Real.sqrt 2)⁻¹ • (u none - u (some none))‖ ^ 2 := by
  calc
    _ = Quaternion.normSq (u none - u (some none)) / 2 := by
      simp [OAI.Analysis.Calculus.Current.timeComponent, OAI.Analysis.Calculus.Quaternion.outer, Quaternion.normSq_def']
      ring
    _ = ‖u none - u (some none)‖ ^ 2 / 2 := by
      rw [Quaternion.normSq_eq_norm_mul_self]
      ring
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
        inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveCurrent_timeComponent_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v x z) =
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).re : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 +
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).im : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 := by
  rw [OAI.Analysis.Calculus.Current.waveCurrent, OAI.Analysis.Calculus.Current.currentMatrix, timeComponent_outer]
  exact waveCurrentTime_norm_sq κ cR cI v hκ x z hY

end OAI.Analysis.PDE.Concentration
end WrapFile0495

noncomputable section WrapFile0989
open Set Filter
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_norm_bound {X V : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup V] {f : X → V} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hC (mem_image_of_mem _ hx)).trans (by linarith [le_max_left C 0])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sublevel_boundary_zero {X : Type*} [TopologicalSpace X]
    {r : X → ℝ} (hr : Continuous r) {x : X} (hx : r x ≤ 0)
    (hxi : x ∉ interior {y | r y ≤ 0}) : r x = 0 := by
  by_contra hn
  have hlt : r x < 0 := lt_of_le_of_ne hx hn
  apply hxi
  apply mem_interior.mpr
  refine ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, ?_, hlt⟩
  exact isOpen_lt hr continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_gradient_bound_from_barriers {n : ℕ} (hn : 1 ≤ n)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact {x | r x ≤ 0}) (hKne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q))).PosSemidef) :
    ∃ G : ℝ, 0 < G ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF.continuous.continuousOn
  have hm := hFpos y hy
  obtain ⟨U, hU, hFU⟩ := exists_compact_norm_bound hF.continuous hK
  obtain ⟨L, hL, hFL⟩ := exists_compact_norm_bound
    (hF.fderiv_right (m := 0) (by norm_num)).continuous hK
  obtain ⟨D₀, hD₀, hBD⟩ := exists_compact_norm_bound
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous hK
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_compact_norm_bound
    (hr.fderiv_right (m := 0) (by norm_num)).continuous hK
  obtain ⟨R, hR, hrR⟩ := exists_compact_norm_bound hr.continuous hK
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (F y / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro u hu huz hub hup hueq x hx
  have hbd : ∀ z ∈ {z | r z ≤ 0}, z ∉ interior {z | r z ≤ 0} → r z = 0 :=
    fun _ hz hzi ↦ sublevel_boundary_zero hr.continuous hz hzi
  have hgrad := quaternionic_gradient_norm_estimate hn hK (hB₀.add hu) hr
    (hF.differentiable (by norm_num)).differentiableOn hup hueq hm hr₀ hL.le hA
    (fun z hz ↦ ⟨hmin (interior_subset hz), (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using hFU z (interior_subset hz))⟩)
    hconvex (fun z hz ↦ hFL z (interior_subset hz))
    (by
      intro z hz hzi
      have hzr := hbd z hz hzi
      exact (boundary_gradient_norm_add_of_barriers (K := {y | r y ≤ 0})
        (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
        (hr.differentiable (by norm_num) z) (huz z hzr) hzr (hreg z hzr)
        hb hbB (fun y (hy : y ∈ {y | r y ≤ 0}) ↦ hub y hy)
        (Eventually.of_forall (fun y ht ↦ show y ∈ {y | r y ≤ 0} from ht.le))).trans
          (add_le_add (hBD z hz) (mul_le_mul_of_nonneg_left (hrD z hz) hB))) hbd
    (fun _ hz ↦ hz) x hx
  change ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x at hgrad
  have hrx : -r x ≤ R := (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hrR x hx)
  have hsplit : fderiv ℝ u x = fderiv ℝ (fun z ↦ B₀ z + u z) x - fderiv ℝ B₀ x := by
    change fderiv ℝ u x = fderiv ℝ (B₀ + u) x - fderiv ℝ B₀ x
    rw [fderiv_add (hB₀.differentiable (by norm_num) x) (hu.differentiable (by norm_num) x)]
    abel
  rw [hsplit]
  have hnorm := (norm_sub_le (fderiv ℝ (fun z ↦ B₀ z + u z) x) (fderiv ℝ B₀ x)).trans
    (add_le_add hgrad (hBD x hx))
  nlinarith [mul_le_mul_of_nonneg_left hrx hc]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0989

noncomputable section WrapFile0995
open Set Filter
open scoped Topology ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_interior_sublevel_of_neg {E : Type*} [TopologicalSpace E]
    {r : E → ℝ} (hr : Continuous r) {x : E} (hx : r x < 0) :
    x ∈ interior {y | r y ≤ 0} := by
  apply mem_interior.mpr
  exact ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, isOpen_lt hr continuous_const, hx⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sublevel_subset_closure_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    {x | r x ≤ 0} ⊆ closure (interior {x | r x ≤ 0}) := by
  intro x hx
  by_cases hz : r x = 0
  · obtain ⟨v, hv⟩ := linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hslope : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ r x v)) := by
      simpa only [hz, sub_zero, smul_eq_mul, div_eq_inv_mul] using
        ((hr.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
    have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior {x | r x ≤ 0} := by
      filter_upwards [hslope.eventually (eventually_lt_nhds hv), self_mem_nhdsWithin] with t ht htp
      apply mem_interior_sublevel_of_neg hr.continuous
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    exact mem_closure_of_tendsto hpoint hnear
  · exact subset_closure (mem_interior_sublevel_of_neg hr.continuous (lt_of_le_of_ne hx hz))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equality_on_regular_sublevel_of_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r f g : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x ∈ interior {x | r x ≤ 0}, f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  exact closure_minimal (t := {y | f y = g y}) (fun y hy ↦ show y ∈ {y | f y = g y} from heq y hy)
    (isClosed_eq hf hg) (sublevel_subset_closure_interior hr hreg hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_posSemidef_on_regular_sublevel {n : ℕ}
    {r ψ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ x ∈ interior {x | r x ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosSemidef := by
  intro x hx
  apply (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mpr
  intro z
  have hc : Continuous (fun y ↦ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) z).re) :=
    continuous_quaternionForm_re (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) continuous_const
  have hsub : interior {y | r y ≤ 0} ⊆
      {y | 0 ≤ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) z).re} := by
    intro y hy
    exact (OAI.OLinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp
      (hpos y hy).posSemidef z
  exact closure_minimal hsub (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) hc)
    (sublevel_subset_closure_interior hr hreg hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0995

noncomputable section WrapFile0996
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem neg_of_mem_interior_regular_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {x : E}
    (hx : x ∈ interior {y | r y ≤ 0}) : r x < 0 := by
  have hle : r x ≤ 0 := interior_subset (s := {y | r y ≤ 0}) hx
  by_contra hn
  have hz : r x = 0 := le_antisymm hle (le_of_not_gt hn)
  have hmax : IsLocalMax r x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [hz] using hy
  exact hreg x hz hmax.fderiv_eq_zero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_regular_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hr : Continuous r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    interior {y | r y ≤ 0} = {y | r y < 0} := by
  ext x
  exact ⟨neg_of_mem_interior_regular_sublevel hreg, mem_interior_sublevel_of_neg hr⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile0996

noncomputable section WrapFile1346
open Set Metric
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance matrixTransportINormedGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance matrixTransportINormedSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance matrixTransportJNormedGroup : NormedAddCommGroup (Matrix J J ℝ) :=
  inferInstanceAs (NormedAddCommGroup (J → J → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance matrixTransportJNormedSpace : NormedSpace ℝ (Matrix J J ℝ) :=
  inferInstanceAs (NormedSpace ℝ (J → J → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance matrixTransportMapNormedGroup :
    NormedAddCommGroup (Matrix J J ℝ →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((J → J → ℝ) →L[ℝ] (I → I → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixReindexLinear (e : I ≃ J) : Matrix J J ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun A i j := A (e i) (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_matrixReindex_le (e : I ≃ J) (A : Matrix J J ℝ) :
    ‖matrixReindexLinear e A‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixReindexCLM (e : I ≃ J) : Matrix J J ℝ →L[ℝ] Matrix I I ℝ :=
  (matrixReindexLinear e).mkContinuous 1 (fun A ↦ by simpa using norm_matrixReindex_le e A)

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_matrixReindexCLM_le (e : I ≃ J) : ‖matrixReindexCLM e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  change ‖matrixReindexLinear e A‖ ≤ 1 * ‖A‖
  simpa only [one_mul] using norm_matrixReindex_le e A

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrixReindex_posDef (e : I ≃ J) {A : Matrix J J ℝ} (hA : A.PosDef) :
    (matrixReindexCLM e A).PosDef := hA.submatrix e.injective

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coefficientReindex {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ I) (Matrix I I ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixReindexCLM e)
    (OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (coordinateReindex e) (coordinateReindex e).isometry A)

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem coefficientReindex_apply {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α)
    (x : EuclideanSpace ℝ I) (i j : I) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficientReindex hα e A) x i j =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value A (coordinateReindex e x) (e i) (e j) := rfl

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_coefficientReindex_le {α : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α) :
    ‖coefficientReindex hα e A‖ ≤ ‖A‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ _).trans
  calc
    _ ≤ 1 * ‖OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (coordinateReindex e) (coordinateReindex e).isometry A‖ :=
      mul_le_mul_of_nonneg_right (norm_matrixReindexCLM_le e) (norm_nonneg _)
    _ ≤ ‖A‖ := by
      rw [one_mul]
      exact OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα _ _ A

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coefficientReindex_supported {α R : ℝ} (hα : 0 ≤ α) (e : I ≃ J)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ J) (Matrix J J ℝ) α)
    (hA : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = 0) :
    ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value (coefficientReindex hα e A) x = 0 := by
  intro x hx
  have he : coordinateReindex e x ∉ closedBall 0 R := by
    simpa only [mem_closedBall, dist_zero_right, (coordinateReindex e).norm_map] using hx
  apply Matrix.ext
  intro i j
  rw [coefficientReindex_apply, hA _ he]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1346

noncomputable section WrapFile1454
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetExtensionFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jetExtensionFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_coordinate_halfspace_holder_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin m) (f : (EuclideanSpace ℝ (Fin m)) → F) (hf : Continuous f) {H M : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ x k → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖f x - f y‖ ≤ H * ‖x-y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) F α,
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧ ‖A‖ ≤ max M H := by
  have hn : ‖(EuclideanSpace.single k 1 : (EuclideanSpace ℝ (Fin m)))‖ = 1 := by simp
  obtain ⟨A, hA, hnorm⟩ := exists_bounded_halfspace_holder_extension
    (EuclideanSpace.single k 1) hn f hf hα hH hM
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hbound)
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hh)
  refine ⟨A, ?_, hnorm⟩
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hA

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_lower_jet_holder_extensions (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε * H + B * M ∧ ‖V‖ ≤ ε * H + B * M := by
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B₀ + 1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hgrad, hvalue, hfirst⟩ := hinterp u hu huc H M hH hM hbound hh
  let D := ε * H + B₀ * M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨U, hU, hUn⟩ := exists_coordinate_halfspace_holder_extension k u hu.continuous
    hα.le hD hM (by simpa only [Real.norm_eq_abs] using hbound)
    (by simpa only [Real.norm_eq_abs] using hvalue)
  obtain ⟨V, hV, hVn⟩ := exists_coordinate_halfspace_holder_extension k (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)) hα.le hD hD hgrad hfirst
  have hDle : D ≤ ε * H + (B₀ + 1) * M := by dsimp [D]; nlinarith
  have hMle : M ≤ ε * H + (B₀ + 1) * M := by
    nlinarith [mul_nonneg hε.le hH, mul_nonneg hB₀.le hM]
  exact ⟨U, V, hU, hV, hUn.trans (max_le hMle hDle),
    hVn.trans (by simpa only [max_self] using hDle)⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1454

noncomputable section WrapFile1064
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_inverse_chart
    (P : E → E) (hP : ContDiff ℝ ∞ P) (x : E) (hPx : P x = 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) x) :
    ∃ (G : E → E) (R : ℝ) (V : Set E),
      ContDiff ℝ ∞ G ∧ 0 < R ∧ IsOpen V ∧ Bornology.IsBounded V ∧ x ∈ V ∧ G 0 = x ∧
      MapsTo G (ball 0 R) V ∧ MapsTo P V (ball 0 R) ∧
      (∀ y ∈ ball 0 R, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) := by
  have hd' : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := hd
  let e := hP.contDiffAt.toOpenPartialHomeomorph P hd' (by simp)
  have hex : x ∈ e.source := hP.contDiffAt.mem_toOpenPartialHomeomorph_source hd' (by simp)
  have he0 : (0 : E) ∈ e.target := by
    simpa only [hPx] using hP.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd' (by simp)
  have ecoe : (e : E → E) = P := rfl
  have heinv : e.symm 0 = x := by
    rw [← hPx]
    exact e.left_inv hex
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.of_le (by simp) : ContDiff ℝ 1 P).continuous_fderiv one_ne_zero
  have hdeq : fderiv ℝ P x = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := hd.fderiv
  have hgoodx : {z : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P z} ∈ 𝓝 x := by
    change (fderiv ℝ P) ⁻¹' {T : E →L[ℝ] E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T} ∈ 𝓝 x
    apply hDP.continuousAt.preimage_mem_nhds
    rw [hdeq]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  have hcont : ContinuousAt e.symm (0 : E) := e.symm.continuousAt he0
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.target ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P (e.symm y) := by
    have hh := hcont.preimage_mem_nhds (by simpa [heinv] using hgoodx)
    exact Filter.Eventually.and (e.open_target.mem_nhds he0) hh
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hF : ContDiffOn ℝ ∞ e.symm (ball 0 ε) := by
    intro y hy
    obtain ⟨hyt, L, hL⟩ := heps hy
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hyt
    · change HasFDerivAt P (L : E →L[ℝ] E) (e.symm y)
      rw [hL]
      exact (hP.differentiable (by simp) _).hasFDerivAt
    · change ContDiffAt ℝ ∞ P (e.symm y)
      exact hP.contDiffAt
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ := OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall (0 : E) (ε / 2)) (isOpen_ball : IsOpen (ball (0 : E) ε))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  let G : E → E := fun y => χ y • e.symm y
  have hG : ContDiff ℝ ∞ G := OAI.Analysis.PDE.Green.contDiff_cutoff_smul isOpen_ball hχ hχzero hF
  have hGeq (y) (hy : y ∈ closedBall (0 : E) (ε / 2)) : G y = e.symm y := by
    change χ y • e.symm y = e.symm y
    rw [(hχone y hy).eq_of_nhds, one_smul]
  let V : Set E := e.source ∩ P ⁻¹' ball 0 (ε / 2)
  have hV : IsOpen V := e.open_source.inter (isOpen_ball.preimage hP.continuous)
  have hVimage : V ⊆ G '' closedBall 0 (ε / 2) := by
    intro z hz
    refine ⟨P z, ball_subset_closedBall hz.2, ?_⟩
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
  refine ⟨G, ε / 2, V, hG, by positivity, hV,
    ((isCompact_closedBall (0 : E) (ε / 2)).image hG.continuous).isBounded.subset hVimage,
    ⟨hex, by change P x ∈ ball 0 (ε / 2); rw [hPx]; exact mem_ball_self (by positivity)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGeq _ (mem_closedBall_self (by positivity)), heinv]
  · intro y hy
    have hyε : y ∈ ball (0 : E) ε := ball_subset_ball (by linarith) hy
    have hyt := (heps hyε).1
    rw [hGeq _ (ball_subset_closedBall hy)]
    refine ⟨e.map_target hyt, ?_⟩
    change P (e.symm y) ∈ ball 0 (ε / 2)
    rw [← ecoe, e.right_inv hyt]
    exact hy
  · exact fun z hz => hz.2
  · intro y hy
    rw [hGeq _ (ball_subset_closedBall hy)]
    exact e.right_inv (heps (ball_subset_ball (by linarith) hy)).1
  · intro z hz
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1064

noncomputable section WrapFile1326
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_directional_cycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 3 u) (v w e x : E) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e)) x v w =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x w e := by
  have h := OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu v w e x
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) e),
    OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) v)] at h
  exact h

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tangentThirdEntry (u : EuclideanSpace ℝ I → ℝ) (k i j : I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  if i = k then
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single j 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
  else
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normal_directional_hessian_entry {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (k i j : I) (x : EuclideanSpace ℝ I) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = tangentThirdEntry u k i j x := by
  by_cases hi : i = k
  · subst i
    simp only [tangentThirdEntry]
    exact (hessian_directional_cycle hu (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) x).symm
  · simp only [tangentThirdEntry, ite_eq_right hi]
    exact hessian_directional_cycle hu _ _ _ _

omit [Fintype I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangentThirdEntry_uses_tangent (k i j : I) (h : (i, j) ≠ (k, k)) :
    (if i = k then j else i) ≠ k := by
  split_ifs with hi
  · intro hj
    exact h (Prod.ext hi hj)
  · exact hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pure_normal_third_eq {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (k : I) (x : EuclideanSpace ℝ I) (R : ℝ) (hA : A x k k ≠ 0)
    (heq : OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = R) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
      (R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x) / A x k k := by
  let H := fun p : I × I => A x p.1 p.2 *
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)
  have hs : (∑ p : I × I, H p) = R := by
    simpa only [H, Fintype.sum_prod_type, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator] using heq
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (I × I)) H
    (Finset.mem_univ (k, k))
  have hknown : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k), H p) =
      ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [H, normal_directional_hessian_entry hu]
  rw [hs, hknown] at hsplit
  apply (eq_div_iff hA).mpr
  dsimp only [H] at hsplit
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1326

noncomputable section WrapFile1425
noncomputable section
open Set Metric InnerProductSpace
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := closedBall x₀ ρ ∩ {x | 0 ≤ x k}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : IsCompact (closedCoordinateHalfPatch k x₀ ρ) :=
  (isCompact_closedBall x₀ ρ).inter_right (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (by fun_prop))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convex_closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : Convex ℝ (closedCoordinateHalfPatch k x₀ ρ) := by
  apply (convex_closedBall x₀ ρ).inter
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x k + b * y k
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hx₀ : x₀ k = 0) :
    (closedCoordinateHalfPatch k x₀ ρ).Nonempty :=
  ⟨x₀, mem_closedBall_self hρ, by simp only [Set.mem_ofPred_eq, hx₀, le_refl]⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_closure_positive_coordinate_patch (k : Fin m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) (hxk : 0 ≤ x k) :
    x ∈ closure (U ∩ {y | 0 < y k}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := by dsimp only [t]; linarith [min_le_left ε δ]
  have htδ : t < δ := by dsimp only [t]; linarith [min_le_right ε δ]
  let y := x + t • EuclideanSpace.single k (1 : ℝ)
  have hdist : dist y x = t := by
    simp [y, dist_eq_norm, norm_smul, abs_of_pos ht]
  refine ⟨y, ⟨hδU (by simpa only [mem_ball, hdist] using htδ), ?_⟩, ?_⟩
  · change 0 < x k + t * (EuclideanSpace.single k (1 : ℝ)) k
    simpa using add_pos_of_nonneg_of_pos hxk ht
  · simpa only [dist_comm x y, hdist] using htε

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equation_on_nonnegative_coordinate_patch
    {F : Type*} [TopologicalSpace F] [T2Space F]
    (k : Fin m) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ U, 0 < x k → f x = g x) :
    ∀ x ∈ U, 0 ≤ x k → f x = g x := by
  intro x hx hxk
  exact (show EqOn f g (U ∩ {y | 0 < y k}) from fun y hy => he y hy.1 hy.2).closure
    hf hg (mem_closure_positive_coordinate_patch k hU hx hxk)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_nondivergenceOperator
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hA : Continuous A) {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (OAI.Analysis.PDE.Schauder.nondivergenceOperator A u) := by
  have hD₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD₁.continuous_fderiv (by norm_num)
  unfold OAI.Analysis.PDE.Schauder.nondivergenceOperator
  fun_prop

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1425
