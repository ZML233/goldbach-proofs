import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Topology.MetricSpace.Thickening
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part034

noncomputable section WrapFile1123
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def differenceQuotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (h : ℝ) (u : E → F) (x : E) : F :=
  h⁻¹ • (u (x + h • v) - u x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotient_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (h : ℝ) (u w : E → F) (x : E) :
    differenceQuotient v h (fun y => u y + w y) x =
      differenceQuotient v h u x + differenceQuotient v h w x := by
  unfold differenceQuotient
  rw [add_sub_add_comm, smul_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotient_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (h : ℝ) (u w : E → ℝ) (x : E) :
    differenceQuotient v h (fun y => u y * w y) x =
      u (x + h • v) * differenceQuotient v h w x + differenceQuotient v h u x * w x := by
  simp only [differenceQuotient, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotient_eq_integral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : E → F) (hu : ContDiff ℝ 1 u) (v x : E) {h : ℝ} (hh : h ≠ 0) :
    differenceQuotient v h u x =
      ∫ t in (0 : ℝ)..1, fderiv ℝ u (x + t • (h • v)) v := by
  have hpath (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • (h • v)) (h • v) t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (h • v)).const_add x
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => u (x + t • (h • v)))
      (h • fderiv ℝ u (x + t • (h • v)) v) t := by
    simpa only [map_smul, Function.comp_def] using!
      (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hpath t)
  have hc : Continuous (fun t : ℝ => fderiv ℝ u (x + t • (h • v)) v) :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((continuous_const.smul hc).intervalIntegrable 0 1)
  simp only [zero_smul, add_zero, one_smul, intervalIntegral.integral_smul] at hi
  unfold differenceQuotient
  rw [← hi, smul_smul, inv_mul_cancel₀ hh, one_smul]

end OAI.Analysis.PDE.Weak
end
end WrapFile1123

noncomputable section WrapFile1124
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotient_neg_step (v : E) (h : ℝ) (u : E → ℝ) (x : E) :
    differenceQuotient v (-h) u x = differenceQuotient v h u (x - h • v) := by
  simp only [differenceQuotient, inv_neg, neg_smul, smul_eq_mul]
  rw [sub_add_cancel]
  simp only [sub_eq_add_neg]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : E) (h : ℝ) {u : E → F} (hu : Continuous u) :
    Continuous (differenceQuotient v h u) := by
  exact (hu.comp (continuous_id.add continuous_const) |>.sub hu).const_smul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : WithTop ℕ∞} (v : E) (h : ℝ) {u : E → F}
    (hu : ContDiff ℝ k u) : ContDiff ℝ k (differenceQuotient v h u) := by
  exact ((hu.comp (contDiff_id.add contDiff_const)).sub hu).const_smul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_differenceQuotient {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (v : E) (h : ℝ) {u : E → F}
    (hu : Differentiable ℝ u) (x w : E) :
    fderiv ℝ (differenceQuotient v h u) x w =
      differenceQuotient v h (fun y ↦ fderiv ℝ u y w) x := by
  have ht : HasFDerivAt (fun y : E ↦ y + h • v) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const _
  have hd := (((hu (x + h • v)).hasFDerivAt.comp x ht).sub
    (hu x).hasFDerivAt).const_smul (h⁻¹)
  change fderiv ℝ (h⁻¹ • ((u ∘ fun y ↦ y + h • v) - u)) x w = _
  rw [hd.fderiv]
  simp [differenceQuotient]

variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddRightInvariant]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_translate_pair (a : E) (u φ : E → ℝ) :
    (∫ x, u (x + a) * φ x ∂μ) = ∫ x, u x * φ (x - a) ∂μ := by
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (fun x ↦ u x * φ (x - a)) a (μ := μ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_differenceQuotient_mul (v : E) (h : ℝ) (u φ : E → ℝ)
    (hzero : Integrable (fun x ↦ u x * φ x) μ)
    (hshift : Integrable (fun x ↦ u (x + h • v) * φ x) μ) :
    (∫ x, differenceQuotient v h u x * φ x ∂μ) =
      -(∫ x, u x * differenceQuotient v (-h) φ x ∂μ) := by
  have hback : Integrable (fun x ↦ u x * φ (x - h • v)) μ := by
    have ht := (measurePreserving_add_right μ (-(h • v))).integrable_comp_of_integrable hshift
    change Integrable (fun x ↦ u (x + -(h • v) + h • v) * φ (x + -(h • v))) μ at ht
    simpa only [neg_add_cancel_right, sub_eq_add_neg] using ht
  calc
    (∫ x, differenceQuotient v h u x * φ x ∂μ) =
        h⁻¹ * ((∫ x, u (x + h • v) * φ x ∂μ) - ∫ x, u x * φ x ∂μ) := by
      simp only [differenceQuotient, smul_eq_mul, sub_mul, mul_assoc]
      rw [integral_const_mul, integral_sub hshift hzero]
    _ = h⁻¹ * ((∫ x, u x * φ (x - h • v) ∂μ) - ∫ x, u x * φ x ∂μ) := by
      rw [integral_translate_pair]
    _ = -(∫ x, u x * differenceQuotient v (-h) φ x ∂μ) := by
      have heq : (fun x ↦ u x * differenceQuotient v (-h) φ x) =
          fun x ↦ -(h⁻¹) * (u x * φ (x - h • v) - u x * φ x) := by
        funext x
        simp only [differenceQuotient, inv_neg, neg_smul, smul_eq_mul, sub_eq_add_neg]
        ring
      rw [heq, integral_const_mul, integral_sub hback hzero]
      ring

end OAI.Analysis.PDE.Weak
end
end WrapFile1124

noncomputable section WrapFile1125
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_unit_interval_integral_sq_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ → F) (hf : Continuous f) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hc : ConvexOn ℝ univ (fun y : F ↦ ‖y‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _) (hf.intervalIntegrable 0 1).1
    ((hf.norm.pow 2).intervalIntegrable 0 1).1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceQuotient_sq_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v x : E) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotient v h u x‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ u (x + t • (h • v)) v‖ ^ 2 := by
  rw [differenceQuotient_eq_integral u hu v x hh]
  apply norm_unit_interval_integral_sq_le
  exact ((hu.continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceQuotient_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v x : E) {h M : ℝ} (hh : h ≠ 0)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (h • v))‖ ≤ M) :
    ‖differenceQuotient v h u x‖ ≤ M * ‖v‖ := by
  rw [differenceQuotient_eq_integral u hu v x hh]
  have hb : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖fderiv ℝ u (x + t • (h • v)) v‖ ≤ M * ‖v‖ := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact ((fderiv ℝ u _).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM t ht') (norm_nonneg v))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure E) [μ.IsAddRightInvariant] [SFinite μ]

omit [SecondCountableTopology E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_differenceQuotient_sq_le (u : E → F) (hu : ContDiff ℝ 1 u)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    (∫⁻ x, ENNReal.ofReal (‖differenceQuotient v h u x‖ ^ 2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let H : E → ℝ → ℝ := fun x t ↦ ‖fderiv ℝ u (x + t • (h • v)) v‖ ^ 2
  have hH : Continuous (fun z : E × ℝ ↦ H z.1 z.2) := by
    exact (((hu.continuous_fderiv one_ne_zero).comp
      (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply
      continuous_const).norm.pow 2
  have hpoint (x : E) : ENNReal.ofReal (‖differenceQuotient v h u x‖ ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (H x t) ∂ν := by
    have harg : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
    have hc0 := hH.comp harg
    have hc : Continuous (H x) := hc0
    have hi : Integrable (H x) ν := (hc.intervalIntegrable (μ := volume) 0 1).1
    have he := ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun t ↦ sq_nonneg _)
    rw [← he]
    apply ENNReal.ofReal_le_ofReal
    simpa only [H, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      norm_differenceQuotient_sq_le u hu v x hh
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (H x t) ∂ν ∂μ := lintegral_mono hpoint
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (H x t) ∂μ ∂ν :=
      lintegral_lintegral_swap hH.measurable.ennreal_ofReal.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
      have he (t : ℝ) : (∫⁻ x, ENNReal.ofReal (H x t) ∂μ) =
          ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2) ∂μ := by
        exact lintegral_add_right_eq_self (fun x ↦ ENNReal.ofReal (‖fderiv ℝ u x v‖ ^ 2))
          (t • (h • v))
      simp only [he, lintegral_const]
      simp [ν]

end OAI.Analysis.PDE.Weak
end
end WrapFile1125

noncomputable section WrapFile1129
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_differenceQuotient_inner (μ : Measure X) [μ.IsAddRightInvariant]
    (v : X) (h : ℝ) (U Φ : X → V)
    (hzero : Integrable (fun x ↦ inner ℝ (U x) (Φ x)) μ)
    (hshift : Integrable (fun x ↦ inner ℝ (U (x + h • v)) (Φ x)) μ) :
    (∫ x, inner ℝ (differenceQuotient v h U x) (Φ x) ∂μ) =
      -(∫ x, inner ℝ (U x) (differenceQuotient v (-h) Φ x) ∂μ) := by
  have hback : Integrable (fun x ↦ inner ℝ (U x) (Φ (x - h • v))) μ := by
    have ht := hshift.comp_add_right (-(h • v))
    simpa only [neg_add_cancel_right, sub_eq_add_neg] using ht
  have htrans : (∫ x, inner ℝ (U (x + h • v)) (Φ x) ∂μ) =
      ∫ x, inner ℝ (U x) (Φ (x - h • v)) ∂μ := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun x ↦ inner ℝ (U x) (Φ (x - h • v)))
        (h • v) (μ := μ))
  have heq : (fun x ↦ inner ℝ (U x) (differenceQuotient v (-h) Φ x)) =
      fun x ↦ -(h⁻¹) * (inner ℝ (U x) (Φ (x - h • v)) - inner ℝ (U x) (Φ x)) := by
    funext x
    simp only [differenceQuotient, inv_neg, neg_smul, real_inner_smul_right,
      sub_eq_add_neg, inner_neg_right, inner_add_right]
    ring
  simp only [differenceQuotient, real_inner_smul_left, inner_sub_left]
  rw [integral_const_mul, integral_sub hshift hzero, htrans]
  change _ = -(∫ x, inner ℝ (U x) (differenceQuotient v (-h) Φ x) ∂μ)
  rw [heq, integral_const_mul, integral_sub hback hzero]
  ring

open OAI.Analysis.PDE.Variational
variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_differenceQuotient (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (differenceQuotient v h u) x =
      differenceQuotient v h (OAI.Analysis.PDE.Variational.cellGradient u) x := by
  ext i
  exact fderiv_differenceQuotient v h hu x (Pi.single i 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_cutoff_square {η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : Differentiable ℝ η) (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ η y ^ 2 * u y) x =
      η x ^ 2 • OAI.Analysis.PDE.Variational.cellGradient u x + (2 * η x * u x) • OAI.Analysis.PDE.Variational.cellGradient η x := by
  ext i
  change fderiv ℝ ((fun y ↦ η y ^ 2) * u) x (Pi.single i 1) = _
  rw [(((hη x).hasFDerivAt.pow 2).mul (hu x).hasFDerivAt).fderiv]
  simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shifted_weak_equation (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (f w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hw : Differentiable ℝ w)
    (hzero : Integrable (fun x ↦ inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient w x)))
    (hshift : Integrable (fun x ↦ inner ℝ (H (x + h • v)) (OAI.Analysis.PDE.Variational.cellGradient w x)))
    (hweak : (∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient (differenceQuotient v (-h) w) x)) =
      ∫ x, f x * differenceQuotient v (-h) w x) :
    (∫ x, inner ℝ (differenceQuotient v h H x) (OAI.Analysis.PDE.Variational.cellGradient w x)) =
      -(∫ x, f x * differenceQuotient v (-h) w x) := by
  rw [integral_differenceQuotient_inner volume v h H (OAI.Analysis.PDE.Variational.cellGradient w) hzero hshift]
  simp_rw [← cellGradient_differenceQuotient v (-h) hw]
  rw [hweak]

end OAI.Analysis.PDE.Weak
end
end WrapFile1129

noncomputable section WrapFile1130
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_differenceQuotient {u : X → ℝ}
    (hu : HasCompactSupport u) (v : X) (h : ℝ) :
    HasCompactSupport (differenceQuotient v h u) := by
  have ht := hu.comp_isClosedEmbedding (Homeomorph.addRight (h • v)).isClosedEmbedding
  have hs := ht.sub hu
  exact hs.comp_left (by simp : h⁻¹ • (0 : ℝ) = 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_differenceQuotient_subset (u : X → ℝ) (v : X) (h : ℝ) :
    tsupport (differenceQuotient v h u) ⊆
      (fun x ↦ x + h • v) ⁻¹' tsupport u ∪ tsupport u := by
  have hs := (tsupport_smul_subset_right (fun _ : X ↦ h⁻¹)
    (fun x ↦ u (x + h • v) - u x)).trans
      (tsupport_sub (fun x ↦ u (x + h • v)) u)
  have ht : tsupport (fun x ↦ u (x + h • v)) =
      (fun x ↦ x + h • v) ⁻¹' tsupport u :=
    tsupport_comp_eq_preimage u (Homeomorph.addRight (h • v))
  rwa [ht] at hs

open OAI.Analysis.PDE.Variational
variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_cellGradient {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (OAI.Analysis.PDE.Variational.cellGradient u) := by
  have hd : HasCompactSupport (fderiv ℝ u) := hu.fderiv (𝕜 := ℝ)
  let T : (OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun L ↦ WithLp.toLp 2 (fun i ↦ L (Pi.single i 1))
  have ht : T 0 = 0 := by ext i; simp [T]
  exact hd.comp_left ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_inner_of_memLp {Y V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure Y}
    {f g : Y → V} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y ↦ inner ℝ (f y) (g y)) μ := by
  apply (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def WeakDivergenceEquation (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) : Prop :=
  ∀ φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      (∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x)) = ∫ x, f x * φ x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.differenceQuotient {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hw : ContDiff ℝ ∞ w) (hws : HasCompactSupport w)
    (hΩ : tsupport w ⊆ Ω)
    (hΩshift : (fun x ↦ x + (-h) • v) ⁻¹' tsupport w ⊆ Ω) :
    (∫ x, inner ℝ (differenceQuotient v h H x) (OAI.Analysis.PDE.Variational.cellGradient w x)) =
      -(∫ x, f x * differenceQuotient v (-h) w x) := by
  have hgrad : MemLp (OAI.Analysis.PDE.Variational.cellGradient w) 2 volume :=
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hw.of_le (by simp))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hws)
  apply shifted_weak_equation v h H f w (hw.differentiable (by simp))
  · exact integrable_inner_of_memLp hH hgrad
  · exact integrable_inner_of_memLp
      (hH.comp_measurePreserving (measurePreserving_add_right volume (h • v))) hgrad
  · apply hweak _ (contDiff_differenceQuotient v (-h) hw)
      (hasCompactSupport_differenceQuotient hws v (-h))
    exact (tsupport_differenceQuotient_subset w v (-h)).trans (union_subset hΩshift hΩ)

end OAI.Analysis.PDE.Weak
end
end WrapFile1130

noncomputable section WrapFile1128
noncomputable section
open Set MeasureTheory
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) [μ.IsAddRightInvariant]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def translateL2 (a : X) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ x + a)
    (measurePreserving_add_right μ a)).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def differenceQuotientL2 (v : X) (h : ℝ) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  h⁻¹ • (translateL2 μ (h • v) - ContinuousLinearMap.id ℝ (Lp V 2 μ))

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coe_translateL2 (a : X) (u : Lp V 2 μ) :
    translateL2 μ a u =ᵐ[μ] fun x ↦ u (x + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right μ a)

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_translateL2 (a : X) (u : Lp V 2 μ) : ‖translateL2 μ a u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u (measurePreserving_add_right μ a)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coe_differenceQuotientL2 (v : X) (h : ℝ) (u : Lp V 2 μ) :
    differenceQuotientL2 μ v h u =ᵐ[μ] differenceQuotient v h u := by
  change (h⁻¹ • (translateL2 μ (h • v) u - u) : Lp V 2 μ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul h⁻¹ (translateL2 μ (h • v) u - u),
    Lp.coeFn_sub (translateL2 μ (h • v) u) u, coe_translateL2 μ (h • v) u] with x hx hy hz
  simp only [Pi.smul_apply, Pi.sub_apply] at hx hy
  rw [hx, hy, hz]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceQuotientL2_le (v : X) (h : ℝ) (u : Lp V 2 μ) :
    ‖differenceQuotientL2 μ v h u‖ ≤ (2 * |h⁻¹|) * ‖u‖ := by
  change ‖h⁻¹ • (translateL2 μ (h • v) u - u)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  have ht := norm_sub_le (translateL2 μ (h • v) u) u
  rw [norm_translateL2] at ht
  nlinarith [mul_le_mul_of_nonneg_left ht (abs_nonneg h⁻¹)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_differenceQuotient (v : X) (h : ℝ) {u : X → V}
    (hu : MemLp u 2 μ) : MemLp (differenceQuotient v h u) 2 μ :=
  ((hu.comp_measurePreserving (measurePreserving_add_right μ (h • v))).sub hu).const_smul h⁻¹

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotientL2_toLp (v : X) (h : ℝ) {u : X → V}
    (hu : MemLp u 2 μ) :
    differenceQuotientL2 μ v h (hu.toLp u) =
      (memLp_differenceQuotient μ v h hu).toLp (differenceQuotient v h u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    hu.coeFn_toLp
  filter_upwards [coe_differenceQuotientL2 μ v h (hu.toLp u), hu.coeFn_toLp, ht,
    (memLp_differenceQuotient μ v h hu).coeFn_toLp]
    with x hx hy hz hw
  rw [hx, hw]
  simp only [differenceQuotient, hy, hz]

variable [CompleteSpace V] [SFinite μ]
  [SecondCountableTopology X]

omit [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceQuotientL2_smooth_le {u : X → V}
    (hu : ContDiff ℝ 1 u) (hu2 : MemLp u 2 μ) (v : X) {h : ℝ} (hh : h ≠ 0)
    (hd2 : MemLp (fun x ↦ fderiv ℝ u x v) 2 μ) :
    ‖differenceQuotientL2 μ v h (hu2.toLp u)‖ ≤
      ‖hd2.toLp (fun x ↦ fderiv ℝ u x v)‖ := by
  let hq := memLp_differenceQuotient μ v h hu2
  have hqs : Integrable (fun x ↦ ‖differenceQuotient v h u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hds : Integrable (fun x ↦ ‖fderiv ℝ u x v‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hd2.aestronglyMeasurable).mp hd2
  have he := lintegral_differenceQuotient_sq_le μ u hu v hh
  rw [← ofReal_integral_eq_lintegral_ofReal hqs (Filter.Eventually.of_forall fun x ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hds (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)] at he
  have hi := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg _)).mp he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [differenceQuotientL2_toLp, OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral,
    OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral]
  exact hi

end OAI.Analysis.PDE.Weak
end
end WrapFile1128

noncomputable section WrapFile1131
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev H1Pair (m : ℕ) :=
  Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) ×
    Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothH1Pair (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : H1Pair m :=
  ⟨(hu.continuous.memLp_of_hasCompactSupport hs).toLp u,
    ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)).toLp (OAI.Analysis.PDE.Variational.cellGradient u)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothH1Graph (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Set (H1Pair m) :=
  {p | ∃ (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u),
    tsupport u ⊆ Ω ∧ smoothH1Pair u hu hs = p}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def H1Zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Set (H1Pair m) := closure (smoothH1Graph Ω)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothH1Pair_value_ae (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : (smoothH1Pair u hu hs).1 =ᵐ[volume] u :=
  (hu.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothH1Pair_gradient_ae (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) : (smoothH1Pair u hu hs).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient u :=
  ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)).coeFn_toLp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothH1Pair_mem_H1Zero {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    (hΩ : tsupport u ⊆ Ω) : smoothH1Pair u hu hs ∈ H1Zero Ω :=
  subset_closure ⟨u, hu, hs, hΩ, rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothH1Pair_difference_bound (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (j : Fin (m + 1))
    {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h (smoothH1Pair u hu hs).1‖ ≤
      ‖(smoothH1Pair u hu hs).2‖ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  let du := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hdc : Continuous du := OAI.Analysis.PDE.Green.continuous_directional hu1 (Pi.single j 1)
  have hds : HasCompactSupport du := hs.fderiv_apply (𝕜 := ℝ) _
  have hd : MemLp du 2 volume := hdc.memLp_of_hasCompactSupport hds
  have hg : MemLp (OAI.Analysis.PDE.Variational.cellGradient u) 2 volume :=
    (OAI.Analysis.PDE.Variational.continuous_cellGradient hu1).memLp_of_hasCompactSupport (hasCompactSupport_cellGradient hs)
  refine (norm_differenceQuotientL2_smooth_le volume hu1
    (hu.continuous.memLp_of_hasCompactSupport hs) (Pi.single j 1) hh hd).trans ?_
  change ‖hd.toLp du‖ ≤ ‖hg.toLp (OAI.Analysis.PDE.Variational.cellGradient u)‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral, OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral]
  apply integral_mono
    ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (OAI.Analysis.PDE.Variational.cellGradient u x) j) 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.difference_bound {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceQuotientL2 volume (Pi.single j 1) h p.1‖ ≤ ‖p.2‖ := by
  have hc : IsClosed {q : H1Pair m |
      ‖differenceQuotientL2 volume (Pi.single j 1) h q.1‖ ≤ ‖q.2‖} :=
    isClosed_le (((differenceQuotientL2 volume (Pi.single j 1) h).continuous.comp
      continuous_fst).norm) continuous_snd.norm
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, _, rfl⟩
  exact smoothH1Pair_difference_bound u hu hs j hh

end OAI.Analysis.PDE.Weak
end
end WrapFile1131

noncomputable section WrapFile1134
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure X}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def scalarField (η : X → ℝ) (x : X) : V →L[ℝ] V :=
  η x • ContinuousLinearMap.id ℝ V

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_scalarField {η : X → ℝ} (hη : Continuous η) :
    Continuous (scalarField (V := V) η) := hη.smul continuous_const

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_scalarField_le (η : X → ℝ) (x : X) :
    ‖scalarField (V := V) η x‖ ≤ |η x| := by
  rw [scalarField, norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
    (abs_nonneg (η x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cutoffL2 (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) : Lp V 2 μ →L[ℝ] Lp V 2 μ :=
  fieldMultiplierCLM (scalarField η) (continuous_scalarField hη).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_scalarField_le η x).trans (hM x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffL2_ae (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u : Lp V 2 μ) :
    cutoffL2 η hη hM u =ᵐ[μ] fun x ↦ η x • u x := by
  exact fieldMultiplierCLM_ae _ _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def vectorField (g : X → V) (x : X) : ℝ →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (g x)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_vectorField {g : X → V} (hg : Continuous g) :
    Continuous (vectorField g) := by
  unfold vectorField
  fun_prop

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_vectorField_le (g : X → V) (x : X) :
    ‖vectorField g x‖ ≤ ‖g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro c
  simp [vectorField, norm_smul, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def vectorProductL2 (g : X → V) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp V 2 μ :=
  fieldMultiplierCLM (vectorField g) (continuous_vectorField hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_vectorField_le g x).trans (hM x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorProductL2_ae (g : X → V) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    vectorProductL2 g hg hM u =ᵐ[μ] fun x ↦ u x • g x := by
  exact fieldMultiplierCLM_ae _ _ _ _

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cutoffH1Pair (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) :
    H1Pair m →L[ℝ] H1Pair m :=
  ((cutoffL2 η hη.continuous hM).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((cutoffL2 η hη.continuous hM).comp (ContinuousLinearMap.snd ℝ _ _)) +
      (vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK).comp
        (ContinuousLinearMap.fst ℝ _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffH1Pair_value_ae (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK p).1 =ᵐ[volume] fun x ↦ η x * p.1 x :=
  cutoffL2_ae η hη.continuous hM p.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffH1Pair_gradient_ae (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ 1 η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK p).2 =ᵐ[volume]
      fun x ↦ η x • p.2 x + p.1 x • OAI.Analysis.PDE.Variational.cellGradient η x := by
  change cutoffL2 η hη.continuous hM p.2 +
    vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1 =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (cutoffL2 η hη.continuous hM p.2)
      (vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1),
    cutoffL2_ae η hη.continuous hM p.2,
    vectorProductL2_ae (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1] with x hx hy hz
  rw [hx]
  simp only [Pi.add_apply, hy, hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_mul {η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hη : Differentiable ℝ η) (hu : Differentiable ℝ u) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ η y * u y) x =
      η x • OAI.Analysis.PDE.Variational.cellGradient u x + u x • OAI.Analysis.PDE.Variational.cellGradient η x := by
  ext i
  change fderiv ℝ (η * u) x (Pi.single i 1) = _
  rw [((hη x).hasFDerivAt.mul (hu x).hasFDerivAt).fderiv]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffH1Pair_smooth (η u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ ∞ η) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) :
    cutoffH1Pair η (hη.of_le (by simp)) hM hK (smoothH1Pair u hu hs) =
      smoothH1Pair (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left := by
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [cutoffH1Pair_value_ae η (hη.of_le (by simp)) hM hK (smoothH1Pair u hu hs),
      smoothH1Pair_value_ae u hu hs,
      smoothH1Pair_value_ae (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left] with x hx hy hz
    rw [hx, hy, hz]
  · apply Lp.ext
    filter_upwards [cutoffH1Pair_gradient_ae η (hη.of_le (by simp)) hM hK (smoothH1Pair u hu hs),
      smoothH1Pair_value_ae u hu hs, smoothH1Pair_gradient_ae u hu hs,
      smoothH1Pair_gradient_ae (fun x ↦ η x * u x) (hη.mul hu) hs.mul_left]
      with x hx hy hz hw
    rw [hx, hy, hz, hw, cellGradient_mul (hη.differentiable (by simp)) (hu.differentiable (by simp))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.cutoff {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    {M K : ℝ} (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hsupport : tsupport η ∩ Ω ⊆ Ω') :
    cutoffH1Pair η (hη.of_le (by simp)) hM hK p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m |
      cutoffH1Pair η (hη.of_le (by simp)) hM hK q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (cutoffH1Pair η (hη.of_le (by simp)) hM hK).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change cutoffH1Pair η (hη.of_le (by simp)) hM hK (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [cutoffH1Pair_smooth η u hη hu hs hM hK]
  apply smoothH1Pair_mem_H1Zero
  intro x hx
  exact hsupport ⟨tsupport_mul_subset_left hx, hΩ (tsupport_mul_subset_right hx)⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1134

noncomputable section WrapFile1135
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotient_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : X) (h : ℝ) (A : X → E →L[ℝ] E) (G : X → E) (x : X) :
    differenceQuotient v h (fun y ↦ A y (G y)) x =
      A (x + h • v) (differenceQuotient v h G x) +
        (differenceQuotient v h A x) (G x) := by
  simp only [differenceQuotient, map_smul, map_sub, smul_apply,
    sub_apply]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weightedYoung {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    2 * a * b ≤ lam * a ^ 2 + lam⁻¹ * b ^ 2 := by
  apply (mul_le_mul_iff_right₀ hlam).mp
  have hi : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
  nlinarith [sq_nonneg (lam * a - b)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_energy_pointwise (A : E →L[ℝ] E) {lam Λ : ℝ}
    (hlam : 0 < lam) (_ : 0 ≤ Λ) (hA : ‖A‖ ≤ Λ)
    (hell : ∀ p : E, lam * ‖p‖ ^ 2 ≤ inner ℝ (A p) p)
    (η u : ℝ) (p g : E) :
    (lam / 2) * η ^ 2 * ‖p‖ ^ 2 ≤
      inner ℝ (A p) (η ^ 2 • p + (2 * η * u) • g) +
        (2 * Λ ^ 2 / lam) * u ^ 2 * ‖g‖ ^ 2 := by
  have hinner : |inner ℝ (A p) g| ≤ Λ * ‖p‖ * ‖g‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((A.le_opNorm p).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
        (norm_nonneg _))
  have hcross : -(2 * |η| * |u| * (Λ * ‖p‖ * ‖g‖)) ≤
      2 * η * u * inner ℝ (A p) g := by
    have hab := neg_abs_le (2 * η * u * inner ℝ (A p) g)
    have hm := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2 * |η| * |u| by positivity)
    norm_num only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hab
    linarith
  have hprincipal := mul_le_mul_of_nonneg_left (hell p) (sq_nonneg η)
  have hy := weightedYoung (show 0 < lam / 2 by positivity)
    (|η| * ‖p‖) (Λ * |u| * ‖g‖)
  have hη : |η| ^ 2 = η ^ 2 := sq_abs η
  have hu : |u| ^ 2 = u ^ 2 := sq_abs u
  have hinv : (lam / 2)⁻¹ = 2 / lam := by field_simp
  rw [hinv] at hy
  simp only [mul_pow, hη, hu] at hy
  simp only [inner_add_right, real_inner_smul_right]
  simp only [div_eq_mul_inv] at hy ⊢
  nlinarith

variable [CompleteSpace E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradient_cutoff_square {η u : E → ℝ}
    (hη : Differentiable ℝ η) (hu : Differentiable ℝ u) (x : E) :
    gradient (fun y ↦ η y ^ 2 * u y) x =
      η x ^ 2 • gradient u x + (2 * η x * u x) • gradient η x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_add, map_smul, map_smul,
    toDual_gradient, toDual_gradient]
  change fderiv ℝ ((fun y ↦ η y ^ 2) * u) x = _
  rw [(((hη x).hasFDerivAt.pow 2).mul (hu x).hasFDerivAt).fderiv]
  ext v
  simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gradient_differenceQuotient (v : E) (h : ℝ) {u : E → ℝ}
    (hu : Differentiable ℝ u) (x : E) :
    gradient (differenceQuotient v h u) x = differenceQuotient v h (gradient u) x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient]
  ext w
  rw [fderiv_differenceQuotient v h hu x w]
  simp [differenceQuotient, toDual_gradient]

end OAI.Analysis.PDE.Weak
end
end WrapFile1135

noncomputable section WrapFile1137
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_differenceQuotientL2 (μ : Measure X) [μ.IsAddRightInvariant]
    (v : X) (h : ℝ) (u w : Lp V 2 μ) :
    inner ℝ (differenceQuotientL2 μ v h u) w =
      -inner ℝ u (differenceQuotientL2 μ v (-h) w) := by
  calc
    _ = ∫ x, inner ℝ (differenceQuotient v h u x) (w x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_differenceQuotientL2 μ v h u] with x hx
      rw [hx]
    _ = -(∫ x, inner ℝ (u x) (differenceQuotient v (-h) w x) ∂μ) := by
      apply integral_differenceQuotient_inner
      · exact integrable_inner_of_memLp (Lp.memLp u) (Lp.memLp w)
      · exact integrable_inner_of_memLp
          ((Lp.memLp u).comp_measurePreserving (measurePreserving_add_right μ (h • v)))
          (Lp.memLp w)
    _ = _ := by
      rw [L2.inner_def]
      congr 1
      apply integral_congr_ae
      filter_upwards [coe_differenceQuotientL2 μ v (-h) w] with x hx
      rw [hx]

end OAI.Analysis.PDE.Weak
end
end WrapFile1137

noncomputable section WrapFile1138
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_differenceQuotient (φ : X → V) (hφ : Differentiable ℝ φ)
    (v x : X) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n ↦ differenceQuotient v (s n) φ x) atTop
      (𝓝 (fderiv ℝ φ x v)) := by
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      (hφ (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hs' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall hs0⟩
  simpa only [slope, sub_zero, zero_smul, add_zero, Function.comp_def, differenceQuotient,
    vsub_eq_sub]
    using hd.tendsto_slope.comp hs'

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_integral_inner_differenceQuotient (μ : Measure X) (u φ : X → V)
    (hu : Integrable u μ) (hφ : ContDiff ℝ 1 φ) (v : X) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ φ x‖ ≤ M) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) :
    Tendsto (fun n ↦ ∫ x, inner ℝ (u x) (differenceQuotient v (s n) φ x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖ * (M * ‖v‖))
  · intro n
    exact hu.aestronglyMeasurable.inner
      (continuous_differenceQuotient v (s n) hφ.continuous).aestronglyMeasurable
  · exact hu.norm.mul_const _
  · intro n
    apply Eventually.of_forall
    intro x
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (norm_differenceQuotient_le φ hφ v x (hs0 n) (fun t _ ↦ hM _)) (norm_nonneg _))
  · apply Eventually.of_forall
    intro x
    exact tendsto_const_nhds.inner (tendsto_differenceQuotient φ
      (hφ.differentiable one_ne_zero) v x hs hs0)

end OAI.Analysis.PDE.Weak
end
end WrapFile1138

noncomputable section WrapFile1140
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasWeakDirectionalDerivative (v : X) (u g : X → V) : Prop :=
  ∀ φ : X → V, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)

omit [SecondCountableTopology X] [CompleteSpace V] [IsLocallyFiniteMeasure μ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_differenceQuotientL2_toLp (v : X) (h : ℝ) (u : Lp V 2 μ)
    {φ : X → V} (hφ : MemLp φ 2 μ) :
    inner ℝ (differenceQuotientL2 μ v h u) (hφ.toLp φ) =
      -(∫ x, inner ℝ (u x) (differenceQuotient v (-h) φ x) ∂μ) := by
  rw [inner_differenceQuotientL2, differenceQuotientL2_toLp, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(memLp_differenceQuotient μ v (-h) hφ).coeFn_toLp] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasWeakDerivative_of_difference_limits (u g : Lp V 2 μ)
    (hu1 : Integrable (u : X → V) μ) (v : X) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0)
    (hlimit : ∀ (w : Lp V 2 μ) (l : ℝ),
      Tendsto (fun n ↦ inner ℝ (differenceQuotientL2 μ v (s n) u) w) atTop (𝓝 l) →
        inner ℝ g w = l) : HasWeakDirectionalDerivative μ v u g := by
  intro φ hφ hφs
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφs
  have hds : HasCompactSupport (fderiv ℝ φ) := hφs.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hds.isCompact_range (hφ.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hM' : ∀ x, ‖fderiv ℝ φ x‖ ≤ M := fun x ↦ hM _ (mem_range_self x)
  have hneg : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs.neg
  have ht := (tendsto_integral_inner_differenceQuotient μ (u : X → V) φ hu1 hφ v
    hM' hneg (fun n ↦ neg_ne_zero.mpr (hs0 n))).neg
  have he := hlimit (hφ2.toLp φ) (-(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) (by
    simpa only [inner_differenceQuotientL2_toLp] using ht)
  rw [L2.inner_def] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [hφ2.coeFn_toLp] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_weakDerivative_of_differenceQuotient_bound (u : Lp V 2 μ)
    (hu1 : Integrable (u : X → V) μ) (v : X) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hs0 : ∀ n, s n ≠ 0) {C : ℝ}
    (hC : ∀ n, ‖differenceQuotientL2 μ v (s n) u‖ ≤ C) :
    ∃ g : Lp V 2 μ, ‖g‖ ≤ C ∧ HasWeakDirectionalDerivative μ v u g := by
  obtain ⟨g, hg, hlimit⟩ := exists_weak_limit_preserving_scalar_limits
    (fun n ↦ differenceQuotientL2 μ v (s n) u) hC
  refine ⟨g, hg, ?_⟩
  intro φ hφ hφs
  have hφ2 : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφs
  have hds : HasCompactSupport (fderiv ℝ φ) := hφs.fderiv (𝕜 := ℝ)
  obtain ⟨M, hM⟩ := (hds.isCompact_range (hφ.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  have hM' : ∀ x, ‖fderiv ℝ φ x‖ ≤ M := fun x ↦ hM _ (mem_range_self x)
  have hneg : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs.neg
  have ht := (tendsto_integral_inner_differenceQuotient μ (u : X → V) φ hu1 hφ v
    hM' hneg (fun n ↦ neg_ne_zero.mpr (hs0 n))).neg
  have he := hlimit (hφ2.toLp φ) (-(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)) (by
    simpa only [inner_differenceQuotientL2_toLp] using ht)
  rw [L2.inner_def] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [hφ2.coeFn_toLp] with x hx
  rw [hx]

end OAI.Analysis.PDE.Weak
end
end WrapFile1140

noncomputable section WrapFile1136
noncomputable section
open MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_cutoffL2_le (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u : Lp E 2 μ) :
    ‖cutoffL2 η hη hM u‖ ≤ M * ‖u‖ :=
  norm_fieldMultiplier_le (scalarField η) (continuous_scalarField hη).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_scalarField_le η x).trans (hM x)) u

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_vectorProductL2_le (g : X → E) (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) (u : Lp ℝ 2 μ) :
    ‖vectorProductL2 g hg hM u‖ ≤ M * ‖u‖ :=
  norm_fieldMultiplier_le (vectorField g) (continuous_vectorField hg).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (norm_vectorField_le g x).trans (hM x)) u

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_cutoffL2 (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (u w : Lp E 2 μ) :
    inner ℝ u (cutoffL2 η hη hM w) = inner ℝ (cutoffL2 η hη hM u) w := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae η hη hM u, cutoffL2_ae η hη hM w] with x hx hy
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldMultiplier_inner (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) (u w : Lp E 2 μ) :
    inner ℝ (fieldMultiplierCLM A hA hM u) w =
      ∫ x, inner ℝ (A x (u x)) (w x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldMultiplierCLM_ae A hA hM u] with x hx
  rw [hx]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldMultiplier_lower_bound (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {M lam : ℝ}
    (hM : ∀ᵐ x ∂μ, ‖A x‖ ≤ M)
    (hell : ∀ᵐ x ∂μ, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v) (u : Lp E 2 μ) :
    lam * ‖u‖ ^ 2 ≤ inner ℝ (fieldMultiplierCLM A hA hM u) u := by
  calc
    _ = ∫ x, lam * inner ℝ (u x) (u x) ∂μ := by
      rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, inner ℝ (fieldMultiplierCLM A hA hM u x) (u x) ∂μ := by
      apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul lam)
        (L2.integrable_inner (𝕜 := ℝ) _ _)
      filter_upwards [fieldMultiplierCLM_ae A hA hM u, hell] with x hx he
      rw [hx, real_inner_self_eq_norm_sq]
      exact he _
    _ = _ := (L2.inner_def _ _).symm

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffL2_fieldMultiplier (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (A : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B)
    (u : Lp E 2 μ) :
    cutoffL2 η hη hM (fieldMultiplierCLM A hA hB u) =
      fieldMultiplierCLM A hA hB (cutoffL2 η hη hM u) := by
  apply Lp.ext
  filter_upwards [cutoffL2_ae η hη hM (fieldMultiplierCLM A hA hB u),
    fieldMultiplierCLM_ae A hA hB u,
    fieldMultiplierCLM_ae A hA hB (cutoffL2 η hη hM u), cutoffL2_ae η hη hM u]
    with x hx hy hz hw
  rw [hx, hy, hz, hw, map_smul]

variable [μ.IsAddRightInvariant]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotientL2_fieldMultiplier (v : X) (h : ℝ)
    (A : X → E →L[ℝ] E) (hA : Continuous A) {M D : ℝ}
    (hM : ∀ x, ‖A x‖ ≤ M) (hD : ∀ x, ‖differenceQuotient v h A x‖ ≤ D)
    (u : Lp E 2 μ) :
    differenceQuotientL2 μ v h
        (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hM) u) =
      fieldMultiplierCLM (fun x ↦ A (x + h • v))
        (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ hM _) (differenceQuotientL2 μ v h u) +
      fieldMultiplierCLM (differenceQuotient v h A)
        (continuous_differenceQuotient v h hA).aestronglyMeasurable
        (Eventually.of_forall hD) u := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (fieldMultiplierCLM_ae A hA.aestronglyMeasurable (Eventually.of_forall hM) u)
  filter_upwards [coe_differenceQuotientL2 μ v h
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hM) u),
    fieldMultiplierCLM_ae A hA.aestronglyMeasurable (Eventually.of_forall hM) u, ht,
    Lp.coeFn_add
      (fieldMultiplierCLM (fun x ↦ A (x + h • v))
        (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hM _) (differenceQuotientL2 μ v h u))
      (fieldMultiplierCLM (differenceQuotient v h A)
        (continuous_differenceQuotient v h hA).aestronglyMeasurable
        (Eventually.of_forall hD) u),
    fieldMultiplierCLM_ae (fun x ↦ A (x + h • v))
      (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hM _) (differenceQuotientL2 μ v h u),
    fieldMultiplierCLM_ae (differenceQuotient v h A)
      (continuous_differenceQuotient v h hA).aestronglyMeasurable
      (Eventually.of_forall hD) u,
    coe_differenceQuotientL2 μ v h u] with x hx hy hz hw hp hq hr
  rw [hx, hw]
  simp only [Pi.add_apply, hp, hq, hr, differenceQuotient, hy, hz,
    map_smul, map_sub, smul_apply, sub_apply]
  module

end OAI.Analysis.PDE.Weak
end
end WrapFile1136

noncomputable section WrapFile1177
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def translateH1Pair (a : OAI.Analysis.PDE.Variational.CellCoordinates m) : H1Pair m →L[ℝ] H1Pair m :=
  (translateL2 (V := ℝ) volume a).prodMap (translateL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) volume a)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def differenceH1Pair (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) : H1Pair m →L[ℝ] H1Pair m :=
  (differenceQuotientL2 (V := ℝ) volume v h).prodMap
    (differenceQuotientL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) volume v h)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_translate {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : Differentiable ℝ u) (a x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.cellGradient (fun y => u (y + a)) x = OAI.Analysis.PDE.Variational.cellGradient u (x + a) := by
  ext i
  change fderiv ℝ (fun y => u (y + a)) x (Pi.single i 1) = _
  have hh := ((hu (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)).fderiv
  simpa using! congrArg (fun L => L (Pi.single i 1)) hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem translateH1Pair_smooth (a : OAI.Analysis.PDE.Variational.CellCoordinates m) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    translateH1Pair a (smoothH1Pair u hu hs) =
      smoothH1Pair (fun x => u (x + a)) (hu.comp (contDiff_id.add contDiff_const))
        (hs.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding) := by
  apply Prod.ext
  · change translateL2 volume a _ = _
    apply Lp.ext
    have hv : (smoothH1Pair u hu hs).1 =ᵐ[volume] u :=
      (hu.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp
    have ht := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hv
    filter_upwards [coe_translateL2 volume a (smoothH1Pair u hu hs).1, ht,
      ((hu.comp (contDiff_id.add contDiff_const)).continuous.memLp_of_hasCompactSupport
        (hs.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding)).coeFn_toLp]
      with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  · change translateL2 volume a _ = _
    apply Lp.ext
    have hv : (smoothH1Pair u hu hs).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient u :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).coeFn_toLp
    have ht := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hv
    have huc : ContDiff ℝ ∞ (fun x => u (x + a)) := hu.comp (contDiff_id.add contDiff_const)
    have hsc := hs.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding
    filter_upwards [coe_translateL2 volume a (smoothH1Pair u hu hs).2, ht,
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (huc.of_le (by simp))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hsc)).coeFn_toLp] with x hx hy hz
    exact hx.trans (hy.trans ((cellGradient_translate (hu.differentiable (by simp)) a x).symm.trans hz.symm))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceH1Pair_smooth (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    differenceH1Pair v h (smoothH1Pair u hu hs) =
      smoothH1Pair (differenceQuotient v h u) (contDiff_differenceQuotient v h hu)
        (hasCompactSupport_differenceQuotient hs v h) := by
  apply Prod.ext
  · change differenceQuotientL2 volume v h
      ((hu.continuous.memLp_of_hasCompactSupport hs).toLp u) = _
    rw [differenceQuotientL2_toLp]
    rfl
  · change differenceQuotientL2 volume v h
      (((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).toLp (OAI.Analysis.PDE.Variational.cellGradient u)) = _
    rw [differenceQuotientL2_toLp]
    apply Lp.ext
    have hg : MemLp (OAI.Analysis.PDE.Variational.cellGradient u) 2 volume :=
      (OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by simp))).memLp_of_hasCompactSupport
      (hasCompactSupport_cellGradient hs)
    have huc := contDiff_differenceQuotient v h hu
    have hsc := hasCompactSupport_differenceQuotient hs v h
    filter_upwards [(memLp_differenceQuotient volume v h hg).coeFn_toLp,
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (huc.of_le (by simp))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hsc)).coeFn_toLp] with x hx hy
    exact hx.trans ((cellGradient_differenceQuotient v h (hu.differentiable (by simp)) x).symm.trans hy.symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.translate {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (a : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hshift : (fun x => x + a) ⁻¹' Ω ⊆ Ω') :
    translateH1Pair a p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m | translateH1Pair a q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (translateH1Pair a).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change translateH1Pair a (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [translateH1Pair_smooth]
  apply smoothH1Pair_mem_H1Zero
  change tsupport (u ∘ (Homeomorph.addRight a)) ⊆ Ω'
  rw [tsupport_comp_eq_preimage u (Homeomorph.addRight a)]
  exact (preimage_mono hΩ).trans hshift

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.difference {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m}
    (hp : p ∈ H1Zero Ω) (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ)
    (hsub : Ω ⊆ Ω') (hshift : (fun x => x + h • v) ⁻¹' Ω ⊆ Ω') :
    differenceH1Pair v h p ∈ H1Zero Ω' := by
  have hc : IsClosed {q : H1Pair m | differenceH1Pair v h q ∈ H1Zero Ω'} :=
    isClosed_closure.preimage (differenceH1Pair v h).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hp
  rintro q ⟨u, hu, hs, hΩ, rfl⟩
  change differenceH1Pair v h (smoothH1Pair u hu hs) ∈ H1Zero Ω'
  rw [differenceH1Pair_smooth]
  apply smoothH1Pair_mem_H1Zero
  exact (tsupport_differenceQuotient_subset u v h).trans
    (union_subset ((preimage_mono hΩ).trans hshift) (hΩ.trans hsub))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.tangential_difference
    (ℓ : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) {p : H1Pair m}
    (hp : p ∈ H1Zero {x | 0 < ℓ x}) (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (hv : ℓ v = 0) (h : ℝ) :
    differenceH1Pair v h p ∈ H1Zero {x | 0 < ℓ x} := by
  apply OAI.Analysis.PDE.Weak.H1Zero.difference hp v h Subset.rfl
  intro x hx
  simpa only [mem_preimage, Set.mem_ofPred_eq, map_add, map_smul, hv, smul_zero, add_zero] using hx

end OAI.Analysis.PDE.Weak
end
end WrapFile1177

noncomputable section WrapFile1141
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X) [μ.IsAddRightInvariant]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotientL2_cutoff (η : X → ℝ) (hη : Continuous η) {M L : ℝ}
    (hM : ∀ x, |η x| ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, |differenceQuotient v h η x| ≤ L) (u : Lp E 2 μ) :
    differenceQuotientL2 μ v h (cutoffL2 η hη hM u) =
      cutoffL2 η hη hM (differenceQuotientL2 μ v h u) +
        cutoffL2 (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
          hL (translateL2 μ (h • v) u) := by
  apply Lp.ext
  have ht := (measurePreserving_add_right μ (h • v)).quasiMeasurePreserving.ae
    (cutoffL2_ae η hη hM u)
  filter_upwards [coe_differenceQuotientL2 μ v h (cutoffL2 η hη hM u),
    cutoffL2_ae η hη hM u, ht,
    Lp.coeFn_add (cutoffL2 η hη hM (differenceQuotientL2 μ v h u))
      (cutoffL2 (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
        hL (translateL2 μ (h • v) u)),
    cutoffL2_ae η hη hM (differenceQuotientL2 μ v h u),
    cutoffL2_ae (differenceQuotient v h η) (continuous_differenceQuotient v h hη)
      hL (translateL2 μ (h • v) u), coe_differenceQuotientL2 μ v h u,
    coe_translateL2 μ (h • v) u] with x hx hy hz hw ha hb hc hd
  rw [hx, hw]
  simp only [Pi.add_apply, ha, hb, hc, hd, differenceQuotient, hy, hz,
    smul_eq_mul]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceQuotientL2_cutoff_le (η : X → ℝ) (hη : Continuous η) {M L : ℝ}
    (hM : ∀ x, |η x| ≤ M) (v : X) (h : ℝ)
    (hL : ∀ x, |differenceQuotient v h η x| ≤ L) (u : Lp E 2 μ) :
    ‖differenceQuotientL2 μ v h (cutoffL2 η hη hM u)‖ ≤
      ‖cutoffL2 η hη hM (differenceQuotientL2 μ v h u)‖ + L * ‖u‖ := by
  rw [differenceQuotientL2_cutoff μ η hη hM v h hL u]
  have hb := norm_cutoffL2_le (differenceQuotient v h η)
    (continuous_differenceQuotient v h hη) hL (translateL2 μ (h • v) u)
  rw [norm_translateL2] at hb
  exact (norm_add_le _ _).trans (add_le_add le_rfl hb)

variable [IsLocallyFiniteMeasure μ]

omit [NormedSpace ℝ X] [μ.IsAddRightInvariant] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_cutoffL2 (η : X → ℝ) (hη : Continuous η)
    (hs : HasCompactSupport η) {M : ℝ} (hM : ∀ x, |η x| ≤ M) (u : Lp E 2 μ) :
    Integrable (cutoffL2 η hη hM u : X → E) μ := by
  have hu : IntegrableOn (cutoffL2 η hη hM u : X → E) (tsupport η) μ := by
    have : IsFiniteMeasure (μ.restrict (tsupport η)) :=
      ⟨by simpa using hs.isCompact.measure_lt_top (μ := μ)⟩
    exact ((Lp.memLp (cutoffL2 η hη hM u)).restrict (tsupport η)).integrable (by norm_num)
  have he : (cutoffL2 η hη hM u : X → E) =ᵐ[μ]
      (tsupport η).indicator (cutoffL2 η hη hM u : X → E) := by
    filter_upwards [cutoffL2_ae η hη hM u] with x hx
    by_cases hxs : x ∈ tsupport η
    · simp [hxs]
    · rw [indicator_of_notMem hxs, hx, image_eq_zero_of_notMem_tsupport hxs, zero_smul]
  exact (hu.integrable_indicator isClosed_closure.measurableSet).congr he.symm

end OAI.Analysis.PDE.Weak
end
end WrapFile1141

noncomputable section WrapFile1178
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.congr_ae
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H H' : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f f' : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : H =ᵐ[volume] H')
    (hf : f =ᵐ[volume] f') : WeakDivergenceEquation Ω H' f' := by
  intro φ hφ hs hΩ
  calc
    (∫ x, inner ℝ (H' x) (OAI.Analysis.PDE.Variational.cellGradient φ x)) =
        ∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) := by
      apply integral_congr_ae
      filter_upwards [hH] with x hx
      rw [hx]
    _ = ∫ x, f x * φ x := hweak φ hφ hs hΩ
    _ = ∫ x, f' x * φ x := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.h1Zero_test
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f) {q : H1Pair m} (hq : q ∈ H1Zero Ω) :
    inner ℝ H q.2 = inner ℝ f q.1 := by
  have hc : IsClosed {p : H1Pair m | inner ℝ H p.2 = inner ℝ f p.1} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  apply closure_minimal (s := smoothH1Graph Ω) _ hc hq
  rintro p ⟨φ, hφ, hs, hΩ, rfl⟩
  change inner ℝ H (smoothH1Pair φ hφ hs).2 = inner ℝ f (smoothH1Pair φ hφ hs).1
  have hgrad : inner ℝ H (smoothH1Pair φ hφ hs).2 =
      ∫ x, inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ht : (smoothH1Pair φ hφ hs).2 =ᵐ[volume] OAI.Analysis.PDE.Variational.cellGradient φ :=
      ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by simp))).memLp_of_hasCompactSupport
        (hasCompactSupport_cellGradient hs)).coeFn_toLp
    filter_upwards [ht] with x hx
    rw [hx]
  have hval : inner ℝ f (smoothH1Pair φ hφ hs).1 = ∫ x, f x * φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ht : (smoothH1Pair φ hφ hs).1 =ᵐ[volume] φ :=
      (hφ.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp
    filter_upwards [ht] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hgrad, hval]
  exact hweak φ hφ hs hΩ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.h1Zero_test_memLp
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f) (hH : MemLp H 2 volume) (hf : MemLp f 2 volume)
    {q : H1Pair m} (hq : q ∈ H1Zero Ω) :
    inner ℝ (hH.toLp H) q.2 = inner ℝ (hf.toLp f) q.1 := by
  exact OAI.Analysis.PDE.Weak.WeakDivergenceEquation.h1Zero_test
    (OAI.Analysis.PDE.Weak.WeakDivergenceEquation.congr_ae hweak hH.coeFn_toLp.symm hf.coeFn_toLp.symm) hq

end OAI.Analysis.PDE.Weak
end
end WrapFile1178

noncomputable section WrapFile1142
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (μ : Measure X)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def HasWeakDirectionalDerivativeOn (Ω : Set X) (v : X) (u g : X → E) : Prop :=
  ∀ φ : X → E, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x, inner ℝ (g x) (φ x) ∂μ) = -(∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ)

omit [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.congr_on
    {Ω : Set X} {v : X} {u g u' g' : X → E}
    (hg : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hu : ∀ᵐ x ∂μ, x ∈ Ω → u x = u' x)
    (hh : ∀ᵐ x ∂μ, x ∈ Ω → g x = g' x) :
    HasWeakDirectionalDerivativeOn μ Ω v u' g' := by
  intro φ hφ hs hsub
  have hl : (∫ x, inner ℝ (g x) (φ x) ∂μ) = ∫ x, inner ℝ (g' x) (φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · simp [image_eq_zero_of_notMem_tsupport hxs]
  have hr : (∫ x, inner ℝ (u x) (fderiv ℝ φ x v) ∂μ) =
      ∫ x, inner ℝ (u' x) (fderiv ℝ φ x v) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hd : fderiv ℝ φ x = 0 := by
        by_contra hd
        exact hxs ((support_fderiv_subset ℝ) hd)
      simp [hd]
  rw [← hl, ← hr]
  exact hg φ hφ hs hsub

omit [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivativeOn.mono {Ω Ω' : Set X} {v : X} {u g : X → E}
    (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) (hsub : Ω' ⊆ Ω) :
    HasWeakDirectionalDerivativeOn μ Ω' v u g :=
  fun φ hφ hs hφsub ↦ hg φ hφ hs (hφsub.trans hsub)

variable [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivative.on
    {Ω : Set X} {v : X} {u g : X → E}
    (hg : HasWeakDirectionalDerivative μ v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v u g :=
  fun φ hφ hs _ ↦ hg φ hφ hs

omit [CompleteSpace E] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasWeakDirectionalDerivative.cutoff_eq_one
    {Ω : Set X} {η : X → ℝ} (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hone : ∀ x ∈ Ω, η x = 1)
    {v : X} {u : Lp E 2 μ} {g : X → E}
    (hg : HasWeakDirectionalDerivative μ v (cutoffL2 η hη hM u) g) :
    HasWeakDirectionalDerivativeOn μ Ω v u g := by
  intro φ hφ hs hsub
  rw [hg φ hφ hs]
  congr 1
  apply integral_congr_ae
  filter_upwards [cutoffL2_ae η hη hM u] with x hx
  by_cases hxs : x ∈ tsupport φ
  · rw [hx, hone x (hsub hxs), one_smul]
  · have hd : fderiv ℝ φ x = 0 := by
      by_contra hd
      exact hxs ((support_fderiv_subset ℝ) hd)
    simp [hd]

end OAI.Analysis.PDE.Weak
end
end WrapFile1142

noncomputable section WrapFile1179
noncomputable section
open Set MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.shifted_h1Zero_test
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) (q : H1Pair m)
    (hq : differenceH1Pair v (-h) q ∈ H1Zero Ω) :
    inner ℝ (differenceQuotientL2 volume v h H) q.2 =
      -inner ℝ f (differenceQuotientL2 volume v (-h) q.1) := by
  have he := hweak.h1Zero_test hq
  change inner ℝ H (differenceQuotientL2 volume v (-h) q.2) =
    inner ℝ f (differenceQuotientL2 volume v (-h) q.1) at he
  rw [inner_differenceQuotientL2, he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem WeakDivergenceEquation.shifted_h1Zero_test_bound
    {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {H : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    {f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hweak : WeakDivergenceEquation Ω H f)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0) {q : H1Pair m}
    (hq : q ∈ H1Zero Ω')
    (hback : differenceH1Pair (Pi.single j 1) (-h) q ∈ H1Zero Ω) :
    |inner ℝ (differenceQuotientL2 volume (Pi.single j 1) h H) q.2| ≤
      ‖f‖ * ‖q.2‖ := by
  rw [hweak.shifted_h1Zero_test (Pi.single j 1) h q hback, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hq j (neg_ne_zero.mpr hh)) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coercive_cutoff_energy_bound (A : E →L[ℝ] E) (P U Q R : E)
    {lam Λ F : ℝ} (hlam : 0 < lam) (_ : 0 ≤ Λ) (hF : 0 ≤ F)
    (hA : ‖A‖ ≤ Λ)
    (hell : lam * ‖P‖ ^ 2 ≤ inner ℝ (A P) P)
    (hQ : ‖Q‖ ≤ ‖P‖ + 2 * ‖U‖)
    (heq : |inner ℝ (A P) (P + (2 : ℝ) • U) + inner ℝ R Q| ≤ F * ‖Q‖) :
    ‖P‖ ^ 2 ≤
      ((F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 / lam +
        4 * (F + ‖R‖) * ‖U‖) / lam := by
  have hcross : |inner ℝ (A P) U| ≤ Λ * ‖P‖ * ‖U‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm P).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
      (norm_nonneg _))
  have hr := abs_real_inner_le_norm R Q
  have he := (le_abs_self _).trans heq
  have hl := neg_abs_le (inner ℝ R Q)
  have hc := neg_abs_le (inner ℝ (A P) U)
  have hqmul := mul_le_mul_of_nonneg_left hQ (show 0 ≤ F + ‖R‖ by positivity)
  have hmain : lam * ‖P‖ ^ 2 ≤
      (F + ‖R‖ + 2 * Λ * ‖U‖) * ‖P‖ + 2 * (F + ‖R‖) * ‖U‖ := by
    simp only [inner_add_right, real_inner_smul_right] at he
    nlinarith
  have hy := weightedYoung hlam ‖P‖ (F + ‖R‖ + 2 * Λ * ‖U‖)
  apply (le_div_iff₀ hlam).mpr
  have hi : (F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 / lam =
      lam⁻¹ * (F + ‖R‖ + 2 * Λ * ‖U‖) ^ 2 := by ring
  rw [hi]
  nlinarith

end OAI.Analysis.PDE.Weak
end
end WrapFile1179

noncomputable section WrapFile1180
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}

omit [NormedSpace ℝ X] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem vectorProductL2_cutoff (η : X → ℝ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ x, |η x| ≤ M) (g : X → E) (hg : Continuous g) {K : ℝ}
    (hK : ∀ x, ‖g x‖ ≤ K) (u : Lp ℝ 2 μ) :
    vectorProductL2 g hg hK (cutoffL2 η hη hM u) =
      cutoffL2 η hη hM (vectorProductL2 g hg hK u) := by
  apply Lp.ext
  filter_upwards [vectorProductL2_ae g hg hK (cutoffL2 η hη hM u),
    cutoffL2_ae η hη hM u, cutoffL2_ae η hη hM (vectorProductL2 g hg hK u),
    vectorProductL2_ae g hg hK u] with x hx hy hz hw
  rw [hx, hy, hz, hw]
  simp [smul_smul]

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffH1Pair_twice_gradient (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ 1 η) {M K : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) (p : H1Pair m) :
    (cutoffH1Pair η hη hM hK (cutoffH1Pair η hη hM hK p)).2 =
      cutoffL2 η hη.continuous hM
        (cutoffL2 η hη.continuous hM p.2 +
          (2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1) := by
  change cutoffL2 η hη.continuous hM
      (cutoffL2 η hη.continuous hM p.2 +
        vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1) +
      vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK
        (cutoffL2 η hη.continuous hM p.1) = _
  rw [vectorProductL2_cutoff, map_add, map_add, map_smul]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffH1Pair_twice_gradient_norm (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hη : ContDiff ℝ 1 η) {K : ℝ}
    (hM : ∀ x, |η x| ≤ 1) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K) (p : H1Pair m) :
    ‖(cutoffH1Pair η hη hM hK (cutoffH1Pair η hη hM hK p)).2‖ ≤
      ‖cutoffL2 η hη.continuous hM p.2‖ +
        2 * ‖vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1‖ := by
  rw [cutoffH1Pair_twice_gradient]
  calc
    _ ≤ 1 * ‖cutoffL2 η hη.continuous hM p.2 +
        (2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1‖ :=
      norm_cutoffL2_le η hη.continuous hM _
    _ ≤ _ := by
      simpa [norm_smul] using norm_add_le
        (cutoffL2 η hη.continuous hM p.2)
        ((2 : ℝ) • vectorProductL2 (OAI.Analysis.PDE.Variational.cellGradient η) (OAI.Analysis.PDE.Variational.continuous_cellGradient hη) hK p.1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.cutoff_difference_test {p : H1Pair m} (hp : p ∈ H1Zero univ)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) {M K : ℝ}
    (hM : ∀ x, |η x| ≤ M) (hK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (v : OAI.Analysis.PDE.Variational.CellCoordinates m) (h : ℝ) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hsub : tsupport η ⊆ Ω) (hshift : (fun x ↦ x + (-h) • v) ⁻¹' tsupport η ⊆ Ω) :
    let q := cutoffH1Pair η (hη.of_le (by simp)) hM hK
      (cutoffH1Pair η (hη.of_le (by simp)) hM hK (differenceH1Pair v h p))
    q ∈ H1Zero (tsupport η) ∧ differenceH1Pair v (-h) q ∈ H1Zero Ω := by
  dsimp only
  have hd := OAI.Analysis.PDE.Weak.H1Zero.difference hp v h (Subset.rfl) (subset_univ _)
  have hc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hd η hη hM hK (inter_subset_left : tsupport η ∩ univ ⊆ tsupport η)
  have hcc := OAI.Analysis.PDE.Weak.H1Zero.cutoff hc η hη hM hK (inter_subset_left : tsupport η ∩ tsupport η ⊆ tsupport η)
  exact ⟨hcc, OAI.Analysis.PDE.Weak.H1Zero.difference hcc v (-h) hsub hshift⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1180

noncomputable section WrapFile1181
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_difference_energy_of_admissible
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    {Ωtest : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hadmissible :
      let q := cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
        (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
          (differenceH1Pair (Pi.single j 1) h p))
      q ∈ H1Zero Ωtest ∧ differenceH1Pair (Pi.single j 1) (-h) q ∈ H1Zero Ω) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  let T := cutoffL2 (V := OAI.Analysis.PDE.Variational.CellVectors m) (μ := volume) η hη.continuous hηM
  let W := vectorProductL2 (μ := volume) (OAI.Analysis.PDE.Variational.cellGradient η)
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by simp))) hηK
  let B := fieldMultiplierCLM (μ := volume) (fun x ↦ A (x + h • v))
    (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ hAM (x + h • v))
  let R := fieldMultiplierCLM (differenceQuotient v h A)
    (continuous_differenceQuotient v h hA).aestronglyMeasurable
    (Eventually.of_forall hDA) p.2
  let P := T (differenceQuotientL2 volume v h p.2)
  let U := W (differenceQuotientL2 volume v h p.1)
  let q := cutoffH1Pair η (hη.of_le (by simp)) hηM hηK
    (cutoffH1Pair η (hη.of_le (by simp)) hηM hηK (differenceH1Pair v h p))
  have hq := hadmissible
  have hQ : q.2 = T (P + (2 : ℝ) • U) :=
    cutoffH1Pair_twice_gradient η (hη.of_le (by simp)) hηM hηK (differenceH1Pair v h p)
  have hQn : ‖q.2‖ ≤ ‖P‖ + 2 * ‖U‖ :=
    cutoffH1Pair_twice_gradient_norm η (hη.of_le (by simp)) hηM hηK (differenceH1Pair v h p)
  have hBn : ‖B‖ ≤ Λ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hΛ
    intro z
    exact norm_fieldMultiplier_le (fun x ↦ A (x + h • v))
      (hA.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hAM (x + h • v)) z
  have hBe : lam * ‖P‖ ^ 2 ≤ inner ℝ (B P) P :=
    fieldMultiplier_lower_bound _ _ _ (Eventually.of_forall fun x ↦ hell (x + h • v)) P
  have hid : inner ℝ
      (differenceQuotientL2 volume v h
        (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2)) q.2 =
      inner ℝ (B P) (P + (2 : ℝ) • U) + inner ℝ R q.2 := by
    rw [differenceQuotientL2_fieldMultiplier v h A hA hAM hDA, inner_add_left]
    congr 1
    rw [hQ, inner_cutoffL2, cutoffL2_fieldMultiplier]
  have he := hweak.shifted_h1Zero_test_bound j hh hq.1 hq.2
  change |inner ℝ (differenceQuotientL2 volume v h _) q.2| ≤ ‖f‖ * ‖q.2‖ at he
  rw [hid] at he
  have hraw := coercive_cutoff_energy_bound B P U q.2 R hlam hΛ (norm_nonneg f) hBn hBe hQn he
  have hUn : ‖U‖ ≤ K * ‖p.2‖ := by
    exact (norm_vectorProductL2_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (OAI.Analysis.PDE.Weak.H1Zero.difference_bound hp j hh) hK0)
  have hRn : ‖R‖ ≤ D * ‖p.2‖ := norm_fieldMultiplier_le (differenceQuotient v h A)
    (continuous_differenceQuotient v h hA).aestronglyMeasurable
    (Eventually.of_forall hDA) p.2
  have hsum : ‖f‖ + ‖R‖ + 2 * Λ * ‖U‖ ≤
      ‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hUn (show 0 ≤ 2 * Λ by positivity)]
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hsum
  have hprod : 4 * (‖f‖ + ‖R‖) * ‖U‖ ≤
      4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖) := by
    exact mul_le_mul (by linarith) hUn (norm_nonneg _)
      (by positivity)
  exact hraw.trans (div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right hsq hlam.le) hprod) hlam.le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_difference_energy
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A) {lam Λ D K : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hK0 : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (j : Fin (m + 1)) {h : ℝ} (hh : h ≠ 0)
    (hDA : ∀ x, ‖differenceQuotient (Pi.single j 1) h A x‖ ≤ D)
    (hsub : tsupport η ⊆ Ω)
    (hshift : (fun x ↦ x + (-h) • Pi.single j 1) ⁻¹' tsupport η ⊆ Ω) :
    ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume (Pi.single j 1) h p.2)‖ ^ 2 ≤
      ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
        4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam := by
  exact interior_difference_energy_of_admissible A hA hlam hΛ hD0 hK0 hAM hell
    p hp f hweak η hη hηM hηK j hh hDA
    (OAI.Analysis.PDE.Weak.H1Zero.cutoff_difference_test hp η hη hηM hηK (Pi.single j 1) h hsub hshift)

end OAI.Analysis.PDE.Weak
end
end WrapFile1181

noncomputable section WrapFile1182
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Weak

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_small_backward_shifts {S Ω : Set X} (hS : IsCompact S)
    (hΩ : IsOpen Ω) (hsub : S ⊆ Ω) (v : X) (hv : ‖v‖ ≤ 1) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧ (∀ n, s n ≠ 0) ∧
      ∀ n, (fun x ↦ x + (-s n) • v) ⁻¹' S ⊆ Ω := by
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_cthickening_subset_open hΩ hsub
  let s : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have hspos : ∀ n, 0 < s n := fun n ↦ div_pos hδ (by positivity)
  have hsbound : ∀ n, s n ≤ δ := by
    intro n
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨s, ?_, fun n ↦ (hspos n).ne', ?_⟩
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    simpa [s, div_eq_mul_inv] using ht
  · intro n x hx
    change x + (-s n) • v ∈ S at hx
    apply hthick
    apply closedBall_subset_cthickening hx δ
    change dist x (x + (-s n) • v) ≤ δ
    simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hspos n)]
    exact (mul_le_mul_of_nonneg_left hv (hspos n).le).trans (by simpa using hsbound n)

end OAI.Analysis.PDE.Weak
end
end WrapFile1182

noncomputable section WrapFile1183
noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_weak_gradient_derivative
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A) {lam Λ D K L : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hweak : WeakDivergenceEquation Ω
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2) f)
    (η : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η)
    (hηM : ∀ x, |η x| ≤ 1) (hηK : ∀ x, ‖OAI.Analysis.PDE.Variational.cellGradient η x‖ ≤ K)
    (hηL : ∀ x, ‖fderiv ℝ η x‖ ≤ L) (hsub : tsupport η ⊆ Ω)
    (j : Fin (m + 1)) :
    ∃ g : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      ‖g‖ ≤ Real.sqrt
        (((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
          4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam) + L * ‖p.2‖ ∧
      HasWeakDirectionalDerivative volume (Pi.single j 1)
        (cutoffL2 η hη.continuous hηM p.2) g := by
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m) := FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m)
  let : CompleteSpace (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) :=
    FiniteDimensional.complete ℝ (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
  let v : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single j 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  obtain ⟨s, hs0, hsn, hshift⟩ :=
    exists_small_backward_shifts hs.isCompact hΩ hsub v hv.le
  let E := ((‖f‖ + D * ‖p.2‖ + 2 * Λ * (K * ‖p.2‖)) ^ 2 / lam +
    4 * (‖f‖ + D * ‖p.2‖) * (K * ‖p.2‖)) / lam
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply exists_weakDerivative_of_differenceQuotient_bound volume
    (cutoffL2 η hη.continuous hηM p.2)
    (integrable_cutoffL2 volume η hη.continuous hs hηM p.2) v hs0 hsn
  intro n
  have hAD : ∀ x, ‖differenceQuotient v (s n) A x‖ ≤ D := by
    intro x
    simpa only [hv, mul_one] using norm_differenceQuotient_le A hA v x (hsn n)
      (fun t _ ↦ hDA _)
  have hηD : ∀ x, |differenceQuotient v (s n) η x| ≤ L := by
    intro x
    simpa only [hv, mul_one, Real.norm_eq_abs] using
      norm_differenceQuotient_le η (hη.of_le (by simp)) v x (hsn n) (fun t _ ↦ hηL _)
  have henergy := interior_difference_energy A hA.continuous hlam hΛ hD hK hAM hell
    p hp f hweak η hη hηM hηK j (hsn n) hAD hsub (hshift n)
  have hn : ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ≤ Real.sqrt E := by
    change ‖cutoffL2 η hη.continuous hηM
      (differenceQuotientL2 volume v (s n) p.2)‖ ^ 2 ≤ E at henergy
    nlinarith [Real.sq_sqrt hE, Real.sqrt_nonneg E,
      norm_nonneg (cutoffL2 η hη.continuous hηM (differenceQuotientL2 volume v (s n) p.2))]
  exact (norm_differenceQuotientL2_cutoff_le volume η hη.continuous hηM v (s n) hηD p.2).trans
    (add_le_add hn le_rfl)

end OAI.Analysis.PDE.Weak
end
end WrapFile1183

noncomputable section WrapFile1184
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothH1Pair_zero :
    smoothH1Pair (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ)) contDiff_const (by simp [HasCompactSupport]) = 0 := by
  apply Prod.ext
  · change (smoothH1Pair _ _ _).1 = (0 : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    apply Lp.ext
    filter_upwards [smoothH1Pair_value_ae (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ))
      contDiff_const (by simp [HasCompactSupport]), Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))]
      with x hx hz
    exact hx.trans hz.symm
  · change (smoothH1Pair _ _ _).2 = (0 : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    apply Lp.ext
    filter_upwards [smoothH1Pair_gradient_ae (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ))
      contDiff_const (by simp [HasCompactSupport]), Lp.coeFn_zero (E := OAI.Analysis.PDE.Variational.CellVectors m) (p := 2)
        (μ := (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))] with x hx hz
    rw [hx, hz]
    ext i
    simp [OAI.Analysis.PDE.Variational.cellGradient]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothH1Pair_add (u w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hus : HasCompactSupport u) (hws : HasCompactSupport w) :
    smoothH1Pair (u + w) (hu.add hw) (hus.add hws) =
      smoothH1Pair u hu hus + smoothH1Pair w hw hws := by
  apply Prod.ext
  · change (smoothH1Pair _ _ _).1 = (smoothH1Pair u hu hus).1 + (smoothH1Pair w hw hws).1
    apply Lp.ext
    filter_upwards [smoothH1Pair_value_ae (u + w) (hu.add hw) (hus.add hws),
      smoothH1Pair_value_ae u hu hus, smoothH1Pair_value_ae w hw hws,
      Lp.coeFn_add (smoothH1Pair u hu hus).1 (smoothH1Pair w hw hws).1]
      with x hx hy hz ha
    rw [hx, ha]
    simp [hy, hz]
  · change (smoothH1Pair _ _ _).2 = (smoothH1Pair u hu hus).2 + (smoothH1Pair w hw hws).2
    apply Lp.ext
    filter_upwards [smoothH1Pair_gradient_ae (u + w) (hu.add hw) (hus.add hws),
      smoothH1Pair_gradient_ae u hu hus, smoothH1Pair_gradient_ae w hw hws,
      Lp.coeFn_add (smoothH1Pair u hu hus).2 (smoothH1Pair w hw hws).2]
      with x hx hy hz ha
    rw [hx, ha]
    simp only [Pi.add_apply, hy, hz]
    exact congrFun (OAI.Analysis.PDE.Variational.cellGradient_add (hu.differentiable (by simp)) (hw.differentiable (by simp))) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothH1Pair_smul (c : ℝ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hu : ContDiff ℝ ∞ u) (hus : HasCompactSupport u) :
    smoothH1Pair (c • u) (hu.const_smul c) hus.smul_left = c • smoothH1Pair u hu hus := by
  apply Prod.ext
  · change (smoothH1Pair _ _ _).1 = c • (smoothH1Pair u hu hus).1
    apply Lp.ext
    filter_upwards [smoothH1Pair_value_ae (c • u) (hu.const_smul c) hus.smul_left,
      smoothH1Pair_value_ae u hu hus, Lp.coeFn_smul c (smoothH1Pair u hu hus).1]
      with x hx hy hz
    rw [hx, hz]
    simp [hy]
  · change (smoothH1Pair _ _ _).2 = c • (smoothH1Pair u hu hus).2
    apply Lp.ext
    filter_upwards [smoothH1Pair_gradient_ae (c • u) (hu.const_smul c) hus.smul_left,
      smoothH1Pair_gradient_ae u hu hus, Lp.coeFn_smul c (smoothH1Pair u hu hus).2]
      with x hx hy hz
    rw [hx, hz]
    simp only [Pi.smul_apply, hy]
    exact congrFun (OAI.Analysis.PDE.Variational.cellGradient_smul c (hu.differentiable (by simp))) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothH1Submodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Submodule ℝ (H1Pair m) :=
  { carrier := smoothH1Graph Ω
    zero_mem' := by
      refine ⟨0, contDiff_const, by simp [HasCompactSupport], by simp, ?_⟩
      exact smoothH1Pair_zero
    , add_mem' := by
      rintro p q ⟨u, hu, hus, huΩ, rfl⟩ ⟨w, hw, hws, hwΩ, rfl⟩
      exact ⟨u + w, hu.add hw, hus.add hws,
        (tsupport_add u w).trans (union_subset huΩ hwΩ), smoothH1Pair_add u w hu hw hus hws⟩
    smul_mem' := by
      rintro c p ⟨u, hu, hus, huΩ, rfl⟩
      exact ⟨c • u, hu.const_smul c, hus.smul_left,
        (tsupport_smul_subset_right (fun _ ↦ c) u).trans huΩ, smoothH1Pair_smul c u hu hus⟩ }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def h1ZeroSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Submodule ℝ (H1Pair m) :=
  (smoothH1Submodule Ω).topologicalClosure

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem h1ZeroSubmodule_coe (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    (h1ZeroSubmodule Ω : Set (H1Pair m)) = H1Zero Ω := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev H1Hilbert (m : ℕ) := WithLp 2 (H1Pair m)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def h1HilbertEquiv : H1Hilbert m ≃L[ℝ] H1Pair m :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def h1ZeroHilbertSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : Submodule ℝ (H1Hilbert m) :=
  (h1ZeroSubmodule Ω).comap h1HilbertEquiv.toLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_h1ZeroHilbertSubmodule (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    IsClosed (h1ZeroHilbertSubmodule Ω : Set (H1Hilbert m)) :=
  (smoothH1Submodule Ω).isClosed_topologicalClosure.preimage h1HilbertEquiv.continuous

end OAI.Analysis.PDE.Weak
end
end WrapFile1184
