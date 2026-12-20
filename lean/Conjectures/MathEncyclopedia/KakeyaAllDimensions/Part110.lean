import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part077
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part097

noncomputable section WrapFile2045
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schur_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {k : X × X → ℝ≥0∞} (hk : Measurable k)
    {a : X → ℝ} (ha : Measurable a) (han : ∀ x, 0 ≤ a x)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, k (x, z) ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, k (x, z) ∂μ) ≤ A) :
    (∫⁻ w, ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
  have hsq (x : X) : ENNReal.ofReal (a x) ^ (2 : ℝ) = ENNReal.ofReal ((a x) ^ 2) := by
    simp only [ENNReal.rpow_two, pow_two, ENNReal.ofReal_mul (han x)]
  have hm1 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w) := by
    fun_prop
  have hm2 : Measurable (fun w : X × X ↦ ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
    fun_prop
  have H1 : (∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod _ hm1.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro x
    change (∫⁻ z, ENNReal.ofReal (a x) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkr : Measurable (fun z ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkr]
    calc
      _ ≤ ENNReal.ofReal (a x) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hrow x) zero_le zero_le
      _ = _ := mul_comm _ _
  have H2 : (∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) ≤
      A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ := by
    rw [lintegral_prod_symm _ hm2.aemeasurable,
      ← lintegral_const_mul _ (ha.ennreal_ofReal.pow_const 2)]
    apply lintegral_mono
    intro z
    change (∫⁻ x, ENNReal.ofReal (a z) ^ (2 : ℝ) * k (x, z) ∂μ) ≤ _
    have hkc : Measurable (fun x ↦ k (x, z)) := by fun_prop
    rw [lintegral_const_mul _ hkc]
    calc
      _ ≤ ENNReal.ofReal (a z) ^ (2 : ℝ) * A := mul_le_mul le_rfl (hcol z) zero_le zero_le
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (1 / 2 : ℝ) *
        (ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) ∂μ.prod μ := by
      apply lintegral_mono
      intro w
      have H : ENNReal.ofReal (a w.1) * ENNReal.ofReal (a w.2) ≤
          ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ)) := by
        rw [hsq, hsq, ← ENNReal.ofReal_mul (han _),
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_nonneg (a w.1 - a w.2)]
      calc
        _ ≤ (ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal (a w.1) ^ (2 : ℝ) + ENNReal.ofReal (a w.2) ^ (2 : ℝ))) * k w :=
          mul_le_mul H le_rfl zero_le zero_le
        _ = _ := by ring
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        ((∫⁻ w, ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w ∂μ.prod μ) +
          ∫⁻ w, ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w ∂μ.prod μ) := by
      have hm12 : Measurable (fun w : X × X ↦
          ENNReal.ofReal (a w.1) ^ (2 : ℝ) * k w + ENNReal.ofReal (a w.2) ^ (2 : ℝ) * k w) := by
        fun_prop
      rw [lintegral_const_mul _ hm12, lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
        (A * (∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) +
          A * ∫⁻ x, ENNReal.ofReal (a x) ^ (2 : ℝ) ∂μ) := by gcongr
    _ = _ := by
      rw [mul_add, ← add_mul]
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schur_complex_quadratic_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K : X × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : Measurable f)
    {A : ℝ≥0∞} (hrow : ∀ x, (∫⁻ z, ‖K (x, z)‖ₑ ∂μ) ≤ A)
    (hcol : ∀ z, (∫⁻ x, ‖K (x, z)‖ₑ ∂μ) ≤ A) :
    ‖∫ w, f w.1 * star (f w.2) * K w ∂μ.prod μ‖ₑ ≤
      A * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have H := schur_quadratic_bound μ hK.enorm hf.norm (fun x ↦ norm_nonneg _) hrow hcol
  simp only [ofReal_norm] at H
  calc
    _ ≤ ∫⁻ w, ‖f w.1 * star (f w.2) * K w‖ₑ ∂μ.prod μ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w, ‖f w.1‖ₑ * ‖f w.2‖ₑ * ‖K w‖ₑ ∂μ.prod μ := by
      apply lintegral_congr
      intro w
      simp
    _ ≤ _ := H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2045

noncomputable section WrapFile2046
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def integralKernel {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) (f : X → ℂ) (y : Y) : ℂ :=
  ∫ x, K (y, x) * f x ∂μ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integralKernel_congr_ae {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Y × X → ℂ) {f g : X → ℂ} (h : f =ᵐ[μ] g) :
    integralKernel μ K f = integralKernel μ K g := by
  funext y
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_integralKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    Measurable (integralKernel μ K f) := by
  rw [integralKernel_congr_ae μ K hf.ae_eq_mk]
  have hm : StronglyMeasurable (fun z : Y × X ↦ K z * hf.mk f z.2) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_kernel_mul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    Integrable (fun x ↦ K (y, x) * f x) μ := by
  have hKm : Measurable (fun x ↦ K (y, x)) := by fun_prop
  apply (hf.norm.const_mul M).mono' (hKm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound (y, x)) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integralKernel_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (y : Y) :
    integralKernel μ K (fun x ↦ f x + g x) y =
      integralKernel μ K f y + integralKernel μ K g y := by
  simp only [integralKernel, mul_add]
  exact integral_add (integrable_kernel_mul μ hK hbound hf y)
    (integrable_kernel_mul μ hK hbound hg y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    {A : ℝ≥0∞} (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ∂ν) ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have hm : AEMeasurable (fun z : Y × X ↦ ‖K z‖ₑ * ‖f z.2‖ₑ) (ν.prod μ) :=
    hK.enorm.aemeasurable.mul hf.comp_snd.enorm
  calc
    _ ≤ ∫⁻ y, ∫⁻ x, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂μ ∂ν := by
      apply lintegral_mono
      intro y
      simpa only [integralKernel, enorm_mul] using
        (enorm_integral_le_lintegral_enorm (fun x ↦ K (y, x) * f x) (μ := μ))
    _ = ∫⁻ x, ∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν ∂μ := lintegral_lintegral_swap hm
    _ ≤ ∫⁻ x, A * ‖f x‖ₑ ∂μ := by
      apply lintegral_mono
      intro x
      change (∫⁻ y, ‖K (y, x)‖ₑ * ‖f x‖ₑ ∂ν) ≤ A * ‖f x‖ₑ
      have hKm : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
      rw [lintegral_mul_const _ hKm]
      exact mul_le_mul (hcol x) le_rfl zero_le zero_le
    _ = _ := lintegral_const_mul'' _ hf.enorm

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2046

noncomputable section WrapFile2047
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gramKernel {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (w : X × X) : ℂ :=
  ∫ y, K (y, w.1) * star (K (y, w.2)) ∂ν

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gramKernel_swap {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (K : Y × X → ℂ) (x z : X) :
    gramKernel ν K (z, x) = star (gramKernel ν K (x, z)) := by
  unfold gramKernel
  change _ = (starRingEnd ℂ) (∫ y, K (y, x) * star (K (y, z)) ∂ν)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with y
  simp [mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_gramKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {K : Y × X → ℂ} (hK : Measurable K) :
    Measurable (gramKernel ν K) := by
  have hm : StronglyMeasurable (fun z : (X × X) × Y ↦
      K (z.2, z.1.1) * star (K (z.2, z.1.2))) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact hm.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integralKernel_mul_star {X Y : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (K : Y × X → ℂ) (f : X → ℂ) (y : Y) :
    integralKernel μ K f y * star (integralKernel μ K f y) =
      ∫ w : X × X, (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ := by
  unfold integralKernel
  change (∫ x, K (y, x) * f x ∂μ) *
    (starRingEnd ℂ) (∫ x, K (y, x) * f x ∂μ) = _
  rw [← integral_conj]
  exact (integral_prod_mul _ _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_gram_integrand
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    Integrable (fun z : Y × (X × X) ↦
      (K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2))
      (ν.prod (μ.prod μ)) := by
  have hdom : Integrable (fun z : Y × (X × X) ↦ M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖))
      (ν.prod (μ.prod μ)) :=
    (integrable_const (M ^ 2 : ℝ)).mul_prod (hf.norm.mul_prod hf.norm)
  have hF1 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.1) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_fst.comp_snd
  have hF2 : AEStronglyMeasurable (fun z : Y × (X × X) ↦ f z.2.2) (ν.prod (μ.prod μ)) :=
    hf.aestronglyMeasurable.comp_snd.comp_snd
  have hK1 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.1)) := by fun_prop
  have hK2 : Measurable (fun z : Y × (X × X) ↦ K (z.1, z.2.2)) := by fun_prop
  apply hdom.mono' ((hK1.aestronglyMeasurable.mul hF1).mul (hK2.aestronglyMeasurable.mul hF2).star)
  filter_upwards [] with z
  change ‖(K (z.1, z.2.1) * f z.2.1) * star (K (z.1, z.2.2) * f z.2.2)‖ ≤
    M ^ 2 * (‖f z.2.1‖ * ‖f z.2.2‖)
  simp only [norm_mul, norm_star]
  calc
    _ ≤ (M * ‖f z.2.1‖) * (M * ‖f z.2.2‖) := by gcongr <;> apply hbound
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integralKernel_gram_identity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ y, integralKernel μ K f y * star (integralKernel μ K f y) ∂ν) =
      ∫ w : X × X, f w.1 * star (f w.2) * gramKernel ν K w ∂μ.prod μ := by
  calc
    _ = ∫ y, (∫ w : X × X,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂μ.prod μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact integralKernel_mul_star μ K f y
    _ = ∫ w : X × X, (∫ y,
        (K (y, w.1) * f w.1) * star (K (y, w.2) * f w.2) ∂ν) ∂μ.prod μ :=
      integral_integral_swap (integrable_gram_integrand μ ν hK hM hbound hf)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with w
      rw [gramKernel, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [star_mul]
      ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2047

noncomputable section WrapFile2052
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_gramKernel_le_of_row_column
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [SFinite ν]
    {K : Y × X → ℂ} (hK : Measurable K) {A B : ℝ≥0∞}
    (hrow : ∀ y, (∫⁻ z, ‖K (y, z)‖ₑ ∂μ) ≤ B)
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A) (x : X) :
    (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B * A := by
  have hm : Measurable (fun w : X × Y ↦ ‖K (w.2, x)‖ₑ * ‖K (w.2, w.1)‖ₑ) := by
    fun_prop
  have hx : Measurable (fun y ↦ ‖K (y, x)‖ₑ) := by fun_prop
  calc
    _ ≤ ∫⁻ z, ∫⁻ y, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂ν ∂μ := by
      apply lintegral_mono
      intro z
      simpa only [gramKernel, ← ofReal_norm, norm_mul, norm_star,
        ENNReal.ofReal_mul (norm_nonneg _)] using
        enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ K (y, x) * star (K (y, z)))
    _ = ∫⁻ y, ∫⁻ z, ‖K (y, x)‖ₑ * ‖K (y, z)‖ₑ ∂μ ∂ν :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, ‖K (y, x)‖ₑ * B ∂ν := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul' le_rfl (hrow y)
    _ = B * ∫⁻ y, ‖K (y, x)‖ₑ ∂ν := by
      simp_rw [mul_comm _ B]
      exact lintegral_const_mul B hx
    _ ≤ B * A := mul_le_mul' le_rfl (hcol x)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2052

noncomputable section WrapFile2056
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_integralKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hbound : ∀ z, ‖K z‖ ≤ M)
    {f : X → ℂ} (hf : Integrable f μ) (y : Y) :
    ‖integralKernel μ K f y‖ ≤ M * ∫ x, ‖f x‖ ∂μ := by
  calc
    _ ≤ ∫ x, ‖K (y, x) * f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖f x‖ ∂μ := by
      apply integral_mono (integrable_kernel_mul μ hK hbound hf y).norm (hf.norm.const_mul M)
      intro x
      change ‖K (y, x) * f x‖ ≤ M * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_sq_eq_enorm_integral_mul_star
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {u : Y → ℂ} (hu : MemLp u 2 ν) :
    (∫⁻ y, ‖u y‖ₑ ^ (2 : ℝ) ∂ν) = ‖∫ y, u y * star (u y) ∂ν‖ₑ := by
  have hi : Integrable (fun y ↦ ‖u y‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hu.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have he (y : Y) : u y * star (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ) := by
    change u y * (starRingEnd ℂ) (u y) = ((‖u y‖ ^ 2 : ℝ) : ℂ)
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' (u y)
  simp_rw [he]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun y ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun y ↦ sq_nonneg _))]
  apply lintegral_congr
  intro y
  simp only [ENNReal.rpow_two, pow_two, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_sq_integralKernel_le_of_measurable
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hT : MemLp (integralKernel μ K f) 2 ν :=
    MemLp.of_bound (measurable_integralKernel μ hK hf.aestronglyMeasurable).aestronglyMeasurable
      (M * ∫ x, ‖f x‖ ∂μ) (Filter.Eventually.of_forall (norm_integralKernel_le μ hK hbound hf))
  rw [lintegral_sq_eq_enorm_integral_mul_star ν hT,
    integralKernel_gram_identity μ ν hK hM hbound hf]
  apply schur_complex_quadratic_bound μ (measurable_gramKernel ν hK) hfm hgram
  intro z
  have he (x : X) : ‖gramKernel ν K (x, z)‖ₑ = ‖gramKernel ν K (z, x)‖ₑ := by
    rw [gramKernel_swap ν K z x]
    simp
  simp_rw [he]
  exact hgram z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_sq_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {B : ℝ≥0∞} (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫⁻ y, ‖integralKernel μ K f y‖ₑ ^ (2 : ℝ) ∂ν) ≤
      B * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Integrable g μ := hf.congr hfg
  rw [integralKernel_congr_ae μ K hfg]
  have H := lintegral_sq_integralKernel_le_of_measurable μ ν hK hM hbound hgram
    hf.aestronglyMeasurable.measurable_mk hg
  have he : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  rwa [he] at H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2056

noncomputable section WrapFile2057
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_integralKernel_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {K : Y × X → ℂ} (hK : Measurable K)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z, ‖K z‖ ≤ M)
    {A B : ℝ≥0∞}
    (hcol : ∀ x, (∫⁻ y, ‖K (y, x)‖ₑ ∂ν) ≤ A)
    (hgram : ∀ x, (∫⁻ z, ‖gramKernel ν K (x, z)‖ₑ ∂μ) ≤ B)
    {f : X → ℂ} (hfm : Measurable f) (hf : Integrable f μ)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    eLpNorm (integralKernel μ K f) (ENNReal.ofReal p) ν ≤
      2 * (A * ENNReal.ofReal (p / (p - 1)) + B * ENNReal.ofReal (p / (2 - p))) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  apply eLpNorm_operator_le_of_L1_L2 μ ν (integralKernel μ K)
    (fun g hg ↦ measurable_integralKernel μ hK hg.aestronglyMeasurable)
    (fun g h hg hh y ↦ integralKernel_add μ hK hbound hg hh y)
    (fun g hg ↦ lintegral_integralKernel_le μ ν hK hg.aestronglyMeasurable hcol)
    (fun g hg _ ↦ lintegral_sq_integralKernel_le μ ν hK hM hbound hgram hg) hfm hf hp hp2

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2057

noncomputable section WrapFile2106
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_average_rpow_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {F : X × Y → ℂ} (hF : Measurable F) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, F (x, y) ∂ν) (ENNReal.ofReal p) μ ^ p ≤
      ∫⁻ y, eLpNorm (fun x ↦ F (x, y)) (ENNReal.ofReal p) μ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have hm : AEStronglyMeasurable (fun x ↦ ∫ y, F (x, y) ∂ν) μ :=
    hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0 hm]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      have hx : Measurable (fun y ↦ F (x, y)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      have H := OAI.Analysis.Fourier.WavePackets.lintegral_rpow_le_mass_mul
        (ν := ν) hx.enorm hp
      have HH := ENNReal.rpow_le_rpow
        (enorm_integral_le_lintegral_enorm (μ := ν) (fun y ↦ F (x, y))) hp0.le
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using HH.trans H
    _ = ∫⁻ y, ∫⁻ x, ‖F (x, y)‖ₑ ^ p ∂μ ∂ν :=
      lintegral_lintegral_swap (hF.enorm.pow_const p).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      exact (OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp0
        (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).symm

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2106

noncomputable section WrapFile2082
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_relation_coloring {X : Type*} (R : X → X → Prop) [DecidableRel R]
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) (hirr : ∀ x, ¬ R x x) (k : ℕ) (hk : 0 < k)
    (S : Finset X)
    (hdeg : ∀ x ∈ S, (S.filter (R x)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun _ ↦ ⟨0, hk⟩, by simp⟩
  | @insert x S hx ih =>
      have hdegS : ∀ y ∈ S, (S.filter (R y)).card < k := by
        intro y hy
        exact (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_insert x S))).trans_lt (hdeg y (Finset.mem_insert_of_mem hy))
      obtain ⟨c, hc⟩ := ih hdegS
      let used : Finset (Fin k) := (S.filter (R x)).image c
      have hu : used.card < k := (Finset.card_image_le).trans_lt
        ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x S))).trans_lt
          (hdeg x (Finset.mem_insert_self x S)))
      have hex : ∃ a : Fin k, a ∉ used := by
        by_contra! h
        have he : used = Finset.univ := Finset.eq_univ_iff_forall.mpr h
        simp [he] at hu
      obtain ⟨a, ha⟩ := hex
      refine ⟨Function.update c x a, ?_⟩
      intro y hy z hz hyz
      by_cases hyx : y = x
      · subst y
        have hzx : z ≠ x := by intro he; subst z; exact hirr x hyz
        have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
        have hcz : c z ∈ used := Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hyz⟩, rfl⟩
        simpa [Function.update_apply, hzx] using (ne_of_mem_of_not_mem hcz ha).symm
      · by_cases hzx : z = x
        · subst z
          have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hcy : c y ∈ used := Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hsymm hyz⟩, rfl⟩
          simpa [Function.update_apply, hyx] using (ne_of_mem_of_not_mem hcy ha)
        · have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
          have hzS : z ∈ S := Finset.mem_of_mem_insert_of_ne hz hzx
          simpa [Function.update_apply, hyx, hzx] using hc y hyS z hzS hyz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_metric_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S : Finset X) (r : ℝ) (k : ℕ) (hk : 0 < k)
    (hdeg : ∀ x ∈ S, (S.filter (fun y ↦ y ≠ x ∧ dist x y < r)).card < k) :
    ∃ c : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → r ≤ dist x y := by
  classical
  obtain ⟨c, hc⟩ := finite_relation_coloring
    (fun x y ↦ y ≠ x ∧ dist x y < r)
    (by intro x y h; exact ⟨h.1.symm, by simpa [dist_comm] using h.2⟩)
    (by intro x h; exact h.1 rfl) k hk S hdeg
  refine ⟨c, ?_⟩
  intro x hx y hy hxy he
  by_contra h
  exact hc x hx y hy ⟨hxy.symm, lt_of_not_ge h⟩ he

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2082

noncomputable section WrapFile2083
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_separated_cover {X : Type*} [PseudoMetricSpace X]
    (S : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset X, T ⊆ S ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ T, dist x y < r := by
  classical
  let separated (T : Finset X) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r ≤ dist x y
  let candidates := S.powerset.filter separated
  have hne : candidates.Nonempty := ⟨∅, by simp [candidates, separated]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image candidates Finset.card hne
  have hsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hsep : separated T := (Finset.mem_filter.mp hT).2
  refine ⟨T, hsub, hsep, ?_⟩
  intro x hx
  by_contra! hfar
  have hxT : x ∉ T := by
    intro h
    have H := hfar x h
    exact hr.not_ge (by simpa using H)
  have hins : separated (insert x T) := by
    intro y hy z hz hyz
    by_cases hyx : y = x
    · subst y
      exact hfar z ((Finset.mem_insert.mp hz).resolve_left hyz.symm)
    · by_cases hzx : z = x
      · subst z
        simpa [dist_comm] using hfar y (Finset.mem_of_mem_insert_of_ne hy hyx)
      · exact hsep y (Finset.mem_of_mem_insert_of_ne hy hyx)
          z (Finset.mem_of_mem_insert_of_ne hz hzx) hyz
  have hinc : insert x T ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub), hins⟩
  have H := hmax (insert x T) hinc
  rw [Finset.card_insert_of_notMem hxT] at H
  omega

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2083

noncomputable section WrapFile2084
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem card_mul_le_of_disjoint_subsets {ι X : Type*} [DecidableEq X]
    (S : Finset ι) (F : Finset X) (B : ι → Finset X) (m : ℕ)
    (hdisj : (S : Set ι).PairwiseDisjoint B)
    (hsub : ∀ i ∈ S, B i ⊆ F) (hcard : ∀ i ∈ S, m ≤ (B i).card) :
    S.card * m ≤ F.card := by
  calc
    S.card * m = ∑ i ∈ S, m := by simp
    _ ≤ ∑ i ∈ S, (B i).card := Finset.sum_le_sum hcard
    _ = (S.biUnion B).card := (Finset.card_biUnion hdisj).symm
    _ ≤ F.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
      exact hsub i hi hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem separated_local_card_bound {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (x : X) (m : ℕ)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card) :
    (S.filter (fun z ↦ dist x z < R)).card * m ≤
      (E.filter (fun y ↦ dist x y < 2 * R)).card := by
  classical
  apply card_mul_le_of_disjoint_subsets
    (S.filter (fun z ↦ dist x z < R))
    (E.filter (fun y ↦ dist x y < 2 * R))
    (fun z ↦ E.filter (fun y ↦ dist z y < ρ)) m
  · intro z hz w hw hzw
    apply Finset.disjoint_left.mpr
    intro y hyz hyw
    have hzS := (Finset.mem_filter.mp hz).1
    have hwS := (Finset.mem_filter.mp hw).1
    have hzy := (Finset.mem_filter.mp hyz).2
    have hwy := (Finset.mem_filter.mp hyw).2
    have htri := dist_triangle z y w
    rw [dist_comm y w] at htri
    have hdist := hsep z hzS w hwS hzw
    linarith
  · intro z hz y hy
    have hxz := (Finset.mem_filter.mp hz).2
    obtain ⟨hyE, hzy⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hyE, ?_⟩
    have htri := dist_triangle x z y
    linarith
  · intro z hz
    exact hlower z (Finset.mem_filter.mp hz).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem separated_density_coloring {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (S E : Finset X) {ρ R : ℝ} (hρR : ρ ≤ R) (m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (hsep : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * ρ ≤ dist z w)
    (hlower : ∀ z ∈ S, m ≤ (E.filter (fun y ↦ dist z y < ρ)).card)
    (hupper : ∀ z ∈ S, (E.filter (fun y ↦ dist z y < 2 * R)).card < k * m) :
    ∃ c : X → Fin k, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → c z = c w → R ≤ dist z w := by
  apply finite_metric_coloring S R k hk
  intro z hz
  have H := (separated_local_card_bound S E hρR z m hsep hlower).trans_lt (hupper z hz)
  have Hcard : (S.filter (fun w ↦ dist z w < R)).card < k :=
    (Nat.mul_lt_mul_right hm).mp H
  apply lt_of_le_of_lt (Finset.card_le_card ?_) Hcard
  intro w hw
  obtain ⟨hwS, hneq, hdist⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hwS, hdist⟩

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2084

noncomputable section WrapFile2085
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_density_layer {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr0 : 0 < r 0) (x : X) (hx : x ∈ E) :
    ∃ j < N,
      K ^ j ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
      (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ (j + 1) := by
  classical
  let P (k : ℕ) : Prop := 0 < k ∧ k ≤ N ∧
    (E.filter (fun y ↦ dist x y < 2 * r k)).card ≤ K ^ k
  have hex : ∃ k, P k := ⟨N, hN, le_rfl, (Finset.card_filter_le _ _).trans hcard⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hkpos : 0 < k := hk.1
  have hkle : k ≤ N := hk.2.1
  have hnext : k - 1 + 1 = k := by omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · by_cases hkone : k = 1
    · have hcount : 0 < (E.filter (fun y ↦ dist x y < 2 * r 0)).card := by
        apply Finset.card_pos.mpr
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hr0)⟩⟩
      convert Nat.succ_le_of_lt hcount using 1 <;> simp [hkone]
    · have hnot : ¬ P (k - 1) := Nat.find_min hex (by omega)
      have hkminus : 0 < k - 1 := by omega
      have hkminusN : k - 1 ≤ N := by omega
      have hlarge : K ^ (k - 1) < (E.filter (fun y ↦ dist x y < 2 * r (k - 1))).card := by
        by_contra! h
        exact hnot ⟨hkminus, hkminusN, h⟩
      exact hlarge.le
  · simpa only [hnext] using hk.2.2

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2085

noncomputable section WrapFile2086
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (hcard : E.card ≤ K ^ N)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hstep : ∀ j < N, 2 * r j ≤ r (j + 1)) :
    ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ E, ∃ j : Fin N, ∃ y ∈ T j, dist x y < 4 * r j := by
  classical
  let A (j : Fin N) : Finset X := E.filter (fun x ↦
    K ^ (j : ℕ) ≤ (E.filter (fun y ↦ dist x y < 2 * r j)).card ∧
    (E.filter (fun y ↦ dist x y < 2 * r (j + 1))).card ≤ K ^ ((j : ℕ) + 1))
  have hex (j : Fin N) : ∃ T : Finset X, ∃ c : X → Fin (K + 1),
      T ⊆ E ∧
      (∀ z ∈ T, ∀ w ∈ T, z ≠ w → c z = c w → r (j + 1) ≤ dist z w) ∧
      ∀ x ∈ A j, ∃ y ∈ T, dist x y < 4 * r j := by
    obtain ⟨T, hTA, hsep, hcover⟩ := finite_separated_cover (A j)
      (show 0 < 4 * r j from mul_pos (by norm_num) (hr j))
    have hTE : T ⊆ E := hTA.trans (Finset.filter_subset _ _)
    have hsmall : ∀ z ∈ T, K ^ (j : ℕ) ≤
        (E.filter (fun y ↦ dist z y < 2 * r j)).card := by
      intro z hz
      exact (Finset.mem_filter.mp (hTA hz)).2.1
    have hlarge : ∀ z ∈ T, (E.filter (fun y ↦ dist z y < 2 * r (j + 1))).card <
        (K + 1) * K ^ (j : ℕ) := by
      intro z hz
      have H := (Finset.mem_filter.mp (hTA hz)).2.2
      have hpow : 0 < K ^ (j : ℕ) := pow_pos hK _
      rw [pow_succ] at H
      nlinarith
    obtain ⟨c, hc⟩ := separated_density_coloring T E (hstep j j.isLt)
      (K ^ (j : ℕ)) (K + 1) (pow_pos hK _) (by omega)
      (by intro z hz w hw hzw; simpa only [show 2 * (2 * r j) = 4 * r j by ring] using hsep z hz w hw hzw)
      hsmall hlarge
    exact ⟨T, c, hTE, hc, hcover⟩
  choose T c hTE hc hcover using hex
  refine ⟨T, c, hTE, hc, ?_⟩
  intro x hx
  obtain ⟨j, hj, hlo, hhi⟩ := exists_density_layer E K N hN hcard r (hr 0) x hx
  let j' : Fin N := ⟨j, hj⟩
  have hxA : x ∈ A j' := Finset.mem_filter.mpr ⟨hx, hlo, hhi⟩
  obtain ⟨y, hy, hxy⟩ := hcover j' x hxA
  exact ⟨j', y, hy, hxy⟩

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2086

noncomputable section WrapFile2087
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sparseScale (M D j : ℕ) : ℝ :=
  (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseScale_succ (M D j : ℕ) :
    sparseScale M D (j + 1) = sparseScale M D j ^ (3 * D + 1) := by
  simp only [sparseScale, pow_succ, pow_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseScale_base_le (M D j : ℕ) :
    4 * ((M : ℝ) + 1) ≤ sparseScale M D j := by
  apply le_self_pow₀
  · have h := Nat.cast_nonneg (α := ℝ) M
    linarith
  · exact (pow_pos (by omega : 0 < 3 * D + 1) j).ne'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseScale_ge_four (M D j : ℕ) : 4 ≤ sparseScale M D j :=
  (by have h := Nat.cast_nonneg (α := ℝ) M; linarith : 4 ≤ 4 * ((M : ℝ) + 1)).trans
    (sparseScale_base_le M D j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseScale_step (M D j : ℕ) (hD : 0 < D) :
    2 * sparseScale M D j ≤ sparseScale M D (j + 1) := by
  rw [sparseScale_succ]
  have hfour := sparseScale_ge_four M D j
  have hsq : 2 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  exact hsq.trans (pow_le_pow_right₀ (by linarith) (by omega))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseScale_separation (M D j : ℕ) :
    (4 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ sparseScale M D (j + 1) := by
  have hfour := sparseScale_ge_four M D j
  have hM : (M : ℝ) ≤ sparseScale M D j := by
    have hb := sparseScale_base_le M D j
    have h0 := Nat.cast_nonneg (α := ℝ) M
    linarith
  have hsq : 4 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  calc
    _ ≤ (sparseScale M D j ^ 2) ^ D * sparseScale M D j ^ D := by gcongr
    _ = sparseScale M D j ^ (3 * D) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ sparseScale M D j ^ (3 * D + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    _ = sparseScale M D (j + 1) := (sparseScale_succ M D j).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseScale_mono (M D : ℕ) : Monotone (sparseScale M D) := by
  intro i j hij
  apply pow_le_pow_right₀ (by have h := Nat.cast_nonneg (α := ℝ) M; linarith)
  exact pow_le_pow_right₀ (by omega : 1 ≤ 3 * D + 1) hij

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2087

noncomputable section WrapFile2088
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_sparse_branching (M N : ℕ) (hM : 1 ≤ M) (hN : 0 < N) :
    ∃ K : ℕ, 0 < K ∧ M ≤ K ^ N ∧
      ((K + 1 : ℕ) : ℝ) ≤ 3 * (M : ℝ) ^ (1 / (N : ℝ)) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a : ℝ := (M : ℝ) ^ (1 / (N : ℝ))
  have ha : 1 ≤ a := Real.one_le_rpow hMr (one_div_nonneg.mpr hNr.le)
  have ha0 : 0 ≤ a := by linarith
  let K := Nat.floor a + 1
  have haK : a ≤ (K : ℝ) := by
    exact le_of_lt (by simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a)
  have haN : a ^ N = (M : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0,
      one_div_mul_cancel (ne_of_gt hNr), Real.rpow_one]
  have hpower : (M : ℝ) ≤ (K : ℝ) ^ N := by
    rw [← haN]
    exact pow_le_pow_left₀ ha0 haK N
  have hMK : M ≤ K ^ N := by exact_mod_cast hpower
  refine ⟨K, by omega, hMK, ?_⟩
  have hfloor := Nat.floor_le ha0
  simp only [K, Nat.cast_add, Nat.cast_one]
  change (Nat.floor a : ℝ) + 1 + 1 ≤ 3 * a
  linarith

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2088

noncomputable section WrapFile2089
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_sparse_cover_quantitative {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (M N D : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M)
    (hN : 0 < N) (hD : 0 < D) :
    ∃ K : ℕ, ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      ((N * (K + 1) : ℕ) : ℝ) ≤ 3 * N * (M : ℝ) ^ (1 / (N : ℝ)) ∧
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w →
        (4 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ dist z w) ∧
      (∀ x ∈ E, ∃ j : Fin N, ∃ y ∈ T j, dist x y < 4 * sparseScale M D j) ∧
      ∀ j : Fin N, 4 * sparseScale M D j ≤
        4 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N) := by
  obtain ⟨K, hK, hMK, hcolor⟩ := exists_sparse_branching M N hM hN
  obtain ⟨T, c, hTE, hsep, hcover⟩ := finite_sparse_cover E K N hK hN (hcard.trans hMK)
    (sparseScale M D)
    (fun j ↦ (by norm_num : (0 : ℝ) < 4).trans_le (sparseScale_ge_four M D j))
    (fun j _ ↦ sparseScale_step M D j hD)
  refine ⟨K, T, c, ?_, hTE, ?_, hcover, ?_⟩
  · have H := mul_le_mul_of_nonneg_left hcolor (Nat.cast_nonneg (α := ℝ) N)
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using H
  · intro j z hz w hw hzw hc
    exact (sparseScale_separation M D j).trans (hsep j z hz w hw hzw hc)
  · intro j
    exact mul_le_mul_of_nonneg_left (sparseScale_mono M D (Nat.le_of_lt j.isLt)) (by norm_num)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2089

noncomputable section WrapFile2090
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparseScale_separation_five (M D j : ℕ) (hM : 1 ≤ M) :
    (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ sparseScale M D (j + 1) := by
  have hbase := sparseScale_base_le M D j
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlarge : 8 ≤ sparseScale M D j := by linarith
  have hsmall : (M : ℝ) ≤ sparseScale M D j := by linarith
  have hsq : 5 * sparseScale M D j ≤ sparseScale M D j ^ 2 := by nlinarith
  calc
    _ ≤ (sparseScale M D j ^ 2) ^ D * sparseScale M D j ^ D := by gcongr
    _ = sparseScale M D j ^ (3 * D) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ sparseScale M D j ^ (3 * D + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := (sparseScale_succ M D j).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unit_ball_sparse_cover {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (E : Finset X) (M N D : ℕ) (hM : 1 ≤ M) (hcard : E.card ≤ M)
    (hN : 0 < N) (hD : 0 < D) :
    ∃ K : ℕ, ∃ T : Fin N → Finset X, ∃ c : Fin N → X → Fin (K + 1),
      ((N * (K + 1) : ℕ) : ℝ) ≤ 3 * N * (M : ℝ) ^ (1 / (N : ℝ)) ∧
      (∀ j, T j ⊆ E) ∧
      (∀ j, ∀ z ∈ T j, ∀ w ∈ T j, z ≠ w → c j z = c j w →
        (5 * sparseScale M D j) ^ D * (M : ℝ) ^ D ≤ dist z w) ∧
      (∀ x, (∃ e ∈ E, dist x e < 1) →
        ∃ j : Fin N, ∃ y ∈ T j, dist x y < 5 * sparseScale M D j) ∧
      ∀ j : Fin N, 5 * sparseScale M D j ≤
        5 * (4 * ((M : ℝ) + 1)) ^ ((3 * D + 1) ^ N) := by
  obtain ⟨K, hK, hMK, hcolor⟩ := exists_sparse_branching M N hM hN
  obtain ⟨T, c, hTE, hsep, hcover⟩ := finite_sparse_cover E K N hK hN (hcard.trans hMK)
    (sparseScale M D)
    (fun j ↦ (by norm_num : (0 : ℝ) < 4).trans_le (sparseScale_ge_four M D j))
    (fun j _ ↦ sparseScale_step M D j hD)
  refine ⟨K, T, c, ?_, hTE, ?_, ?_, ?_⟩
  · have H := mul_le_mul_of_nonneg_left hcolor (Nat.cast_nonneg (α := ℝ) N)
    simpa only [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using H
  · intro j z hz w hw hzw hc
    exact (sparseScale_separation_five M D j hM).trans (hsep j z hz w hw hzw hc)
  · intro x hx
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨j, y, hy, hey⟩ := hcover e he
    refine ⟨j, y, hy, ?_⟩
    have hr := sparseScale_ge_four M D j
    have htri := dist_triangle x e y
    linarith
  · intro j
    exact mul_le_mul_of_nonneg_left (sparseScale_mono M D (Nat.le_of_lt j.isLt)) (by norm_num)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2090

noncomputable section WrapFile2092
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_cover_growth_bound {M α : ℝ} (hM : 1 ≤ M) (hα : 0 ≤ α)
    (N k : ℕ) :
    (3 * N * M ^ (1 / (N : ℝ))) * (5 * (4 * (M + 1)) ^ k) ^ α ≤
      (3 * N * (5 * (8 : ℝ) ^ k) ^ α) * M ^ (1 / (N : ℝ) + k * α) := by
  have hM0 : 0 < M := by linarith
  have hbase : 4 * (M + 1) ≤ 8 * M := by linarith
  calc
    _ ≤ (3 * N * M ^ (1 / (N : ℝ))) * (5 * (8 * M) ^ k) ^ α := by
      gcongr
    _ = (3 * N * M ^ (1 / (N : ℝ))) *
        ((5 * (8 : ℝ) ^ k) ^ α * M ^ ((k : ℝ) * α)) := by
      rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (pow_nonneg hM0.le k),
        ← Real.rpow_natCast_mul hM0.le]
    _ = _ := by
      rw [Real.rpow_add hM0]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_sparse_cover_loss {ε : ℝ} (hε : 0 < ε) (D : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
      1 / (N : ℝ) + (((3 * D + 1) ^ N : ℕ) : ℝ) * α < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : 0 < (N : ℝ) := (div_pos (by norm_num) hε).trans hN
  have hNnat : 0 < N := by exact_mod_cast hN0
  have hhalf : 1 / (N : ℝ) < ε / 2 := by
    apply (div_lt_iff₀ hN0).mpr
    have H := (div_lt_iff₀ hε).mp hN
    nlinarith
  let k : ℝ := (((3 * D + 1) ^ N : ℕ) : ℝ)
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast pow_pos (by omega : 0 < 3 * D + 1) N
  refine ⟨N, hNnat, ε / (4 * k), div_pos hε (by positivity), ?_⟩
  change 1 / (N : ℝ) + k * (ε / (4 * k)) < ε
  have he : k * (ε / (4 * k)) = ε / 4 := by field_simp
  rw [he]
  linarith

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2092

noncomputable section WrapFile2049
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_subset_nearby_ball {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    {x : Space n} (hx : |‖x‖ - 1| ≤ δ) :
    OAI.OMeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x) ⊆ ball x (2 * δ) := by
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have hxu : x = ‖x‖ • u := by simp [u, smul_smul, hx0.ne']
  have hdist : dist u x = |‖x‖ - 1| := by
    rw [dist_eq_norm]
    nth_rw 1 [hxu]
    rw [show u - ‖x‖ • u = (1 - ‖x‖) • u by simp [sub_smul], norm_smul, hu,
      mul_one, Real.norm_eq_abs, abs_sub_comm]
  intro ω hω
  rw [mem_ball]
  have hcap : dist ω u ≤ δ / 32 := by simpa only [dist_eq_norm] using hω.2
  calc
    dist ω x ≤ dist ω u + dist u x := dist_triangle _ _ _
    _ ≤ δ / 32 + δ := add_le_add hcap (by simpa only [hdist] using hx)
    _ < 2 * δ := by linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphere_neighborhood_mass_lower {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ x : Space n,
      |‖x‖ - 1| ≤ δ → ENNReal.ofReal (c * δ ^ (n - 1)) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x (2 * δ)) := by
  obtain ⟨c, C, hc, hC, H⟩ := packetCap_real_comparable hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf x hx
  have hx0 : 0 < ‖x‖ := by have := (abs_le.mp hx).1; linarith
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
  have HL := (H δ (‖x‖⁻¹ • x) hδ (by linarith) hu).1
  calc
    _ ≤ ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x))) :=
      ENNReal.ofReal_le_ofReal HL
    _ = OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.OMeasureTheory.Kakeya.packetCap δ (‖x‖⁻¹ • x)) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := measure_mono (packetCap_subset_nearby_ball hδ hδhalf hx)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2049

noncomputable section WrapFile2050
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphere_ball_mass_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ x : Space n,
      OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
  obtain ⟨c, A, hc, hA, H⟩ := packetCap_real_comparable hn
  let m := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let C := (A + m + 1) * 64 ^ (n - 1)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ hρ x
  have hcoeff : A ≤ A + m + 1 := by linarith
  have hfull : OAI.Analysis.Fourier.Restriction.sphereMeasure n univ = ENNReal.ofReal m := by
    dsimp [m]
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hsmall : 64 * ρ ≤ 1
  · by_cases hex : ∃ v : Space n, ‖v‖ = 1 ∧ dist v x < ρ
    · obtain ⟨v, hv, hvx⟩ := hex
      have hsub : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.OMeasureTheory.Kakeya.packetCap (64 * ρ) v) := by
        apply measure_mono_ae
        filter_upwards [OAI.OMeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
        intro hωx
        refine ⟨hω, ?_⟩
        have ht := dist_triangle ω x v
        have hωx' : dist ω x < ρ := hωx
        rw [dist_comm x v] at ht
        rw [← dist_eq_norm]
        linarith
      have hcap := (H (64 * ρ) v (by positivity) hsmall hv).2
      calc
        _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n (OAI.OMeasureTheory.Kakeya.packetCap (64 * ρ) v) := hsub
        _ = ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (OAI.OMeasureTheory.Kakeya.packetCap (64 * ρ) v)) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal (A * (64 * ρ) ^ (n - 1)) := ENNReal.ofReal_le_ofReal hcap
        _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [C]
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    · have hzero : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) = 0 := by
        have hle : OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball x ρ) ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n ∅ := by
          apply measure_mono_ae
          filter_upwards [OAI.OMeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
          intro hmem
          exact False.elim (hex ⟨ω, hω, hmem⟩)
        simpa only [measure_empty, nonpos_iff_eq_zero] using hle
      rw [hzero]
      exact bot_le
  · have hone : 1 ≤ (64 * ρ) ^ (n - 1) := one_le_pow₀ (by linarith)
    calc
      _ ≤ OAI.Analysis.Fourier.Restriction.sphereMeasure n univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal m := hfull
      _ ≤ ENNReal.ofReal (C * ρ ^ (n - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        rw [mul_assoc, ← mul_pow]
        calc
          m ≤ A + m + 1 := by linarith
          _ ≤ (A + m + 1) * (64 * ρ) ^ (n - 1) := le_mul_of_one_le_right (by positivity) hone

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2050

noncomputable section WrapFile2060
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_ball_add {n : ℕ} (F : Space n → ℝ≥0∞) (ω : Space n) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, F (ω + v)) = ∫⁻ ξ in ball ω ρ, F ξ := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  rw [← lintegral_add_left_eq_self ((ball ω ρ).indicator F) ω]
  apply lintegral_congr
  intro v
  have he : ω + v ∈ ball ω ρ ↔ v ∈ ball (0 : Space n) ρ := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
  by_cases hv : v ∈ ball (0 : Space n) ρ
  · simp only [indicator_of_mem hv, indicator_of_mem (he.mpr hv)]
  · simp only [indicator_of_notMem hv, indicator_of_notMem (mt he.mp hv)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphere_ball_average_identity {n : ℕ} {F : Space n → ℝ≥0∞}
    (hF : Measurable F) (ρ : ℝ) :
    (∫⁻ v in ball (0 : Space n) ρ, ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∫⁻ ξ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ ρ) := by
  have hm : Measurable (fun z : Space n × Space n ↦ F (z.2 + z.1)) := by fun_prop
  let G : Space n × Space n → ℝ≥0∞ := fun z ↦ (ball z.1 ρ).indicator F z.2
  have hG : Measurable G := by
    have hset : MeasurableSet {z : Space n × Space n | z.2 ∈ ball z.1 ρ} := by
      change MeasurableSet {z : Space n × Space n | dist z.2 z.1 < ρ}
      exact (isOpen_lt (show Continuous (fun z : Space n × Space n ↦ dist z.2 z.1) by fun_prop)
        continuous_const).measurableSet
    exact (hF.comp measurable_snd).indicator hset
  calc
    _ = ∫⁻ ω, ∫⁻ v in ball (0 : Space n) ρ, F (ω + v) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := (volume : Measure (Space n)).restrict (ball 0 ρ))
        (ν := OAI.Analysis.Fourier.Restriction.sphereMeasure n) hm.aemeasurable
    _ = ∫⁻ ω, ∫⁻ ξ, G (ω, ξ) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_congr
      intro ω
      rw [lintegral_ball_add, ← lintegral_indicator measurableSet_ball]
    _ = ∫⁻ ξ, ∫⁻ ω, G (ω, ξ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      lintegral_lintegral_swap (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (ν := (volume : Measure (Space n))) hG.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro ξ
      have he : (fun ω ↦ G (ω, ξ)) = (ball ξ ρ).indicator (fun _ ↦ F ξ) := by
        funext ω
        dsimp [G]
        have hh : ξ ∈ ball ω ρ ↔ ω ∈ ball ξ ρ := by simp only [mem_ball, dist_comm]
        by_cases hw : ω ∈ ball ξ ρ
        · simp only [indicator_of_mem hw, indicator_of_mem (hh.mpr hw)]
        · simp only [indicator_of_notMem hw, indicator_of_notMem (mt hh.mp hw)]
      rw [he, lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2060

noncomputable section WrapFile2061
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sphericalAnnulus {n : ℕ} (δ : ℝ) : Set (Space n) := {x | |‖x‖ - 1| ≤ δ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_sphericalAnnulus {n : ℕ} (δ : ℝ) : MeasurableSet (sphericalAnnulus (n := n) δ) := by
  exact (isClosed_le (show Continuous (fun x : Space n ↦ |‖x‖ - 1|) by fun_prop)
    continuous_const).measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphere_thickening_energy {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℝ≥0∞,
      Measurable F → ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, F ξ) ≤
        ∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, F (ω + v) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  obtain ⟨c, hc, Hc⟩ := sphere_neighborhood_mass_lower hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF
  rw [sphere_ball_average_identity hF]
  calc
    _ = ∫⁻ ξ in sphericalAnnulus δ, F ξ * ENNReal.ofReal (c * δ ^ (n - 1)) := by
      rw [lintegral_mul_const'' _ hF.aemeasurable]
      exact mul_comm _ _
    _ ≤ ∫⁻ ξ in sphericalAnnulus δ, F ξ * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ (2 * δ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_sphericalAnnulus δ)] with ξ hξ
      exact mul_le_mul' le_rfl (Hc δ hδ hδhalf ξ hξ)
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2061

noncomputable section WrapFile2062
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphere_thickening_norm {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ (F : Space n → ℂ), Measurable F → ∀ p : ℝ, 0 < p → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_energy hn
  refine ⟨c, hc, ?_⟩
  intro δ hδ hδhalf F hF p hp B hB
  have H := HC δ hδ hδhalf (fun ξ ↦ ‖F ξ‖ₑ ^ p) (hF.enorm.pow_const p)
  have Hup : (∫⁻ v in ball (0 : Space n) (2 * δ), ∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      B ^ p * volume (ball (0 : Space n) (2 * δ)) := by
    calc
      _ ≤ ∫⁻ _v in ball (0 : Space n) (2 * δ), B ^ p := by
        apply lintegral_mono
        intro v
        change (∫⁻ ω, ‖F (ω + v)‖ₑ ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B ^ p
        have hm : AEStronglyMeasurable (fun ω ↦ F (ω + v)) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
          (hF.comp (measurable_id.add_const v)).aestronglyMeasurable
        rw [OAI.Analysis.Fourier.BochnerRiesz.lintegral_enorm_rpow_eq_eLpNorm_pow hm hp]
        exact ENNReal.rpow_le_rpow (hB v) hp.le
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hA0 : ENNReal.ofReal (c * δ ^ (n - 1)) ≠ 0 := by positivity
  have HI : (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p) ≤
      ((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p := by
    calc
      _ = (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (ENNReal.ofReal (c * δ ^ (n - 1)) * (∫⁻ ξ in sphericalAnnulus δ, ‖F ξ‖ₑ ^ p)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hA0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ *
          (B ^ p * volume (ball (0 : Space n) (2 * δ))) := mul_le_mul' le_rfl (H.trans Hup)
      _ = _ := by ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
    hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (((ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ))) * B ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow HI (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2062

noncomputable section WrapFile2063
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_ofReal_positive {a : ℝ} (ha : 0 < a) :
    (ENNReal.ofReal a)⁻¹ = ENNReal.ofReal a⁻¹ := by
  have H := ENNReal.ofReal_rpow_of_pos ha (p := -1)
  simpa only [ENNReal.rpow_neg_one, Real.rpow_neg_one] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thin_annulus_scale {n : ℕ} (hn : 1 ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    (ENNReal.ofReal (c * δ ^ (n - 1)))⁻¹ * volume (ball (0 : Space n) (2 * δ)) =
      (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) * ENNReal.ofReal δ := by
  rw [inverse_ofReal_positive (by positivity),
    Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 2 * δ)]
  simp only [Space, finrank_euclideanSpace_fin]
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : (c * δ ^ (n - 1))⁻¹ * (2 * δ) ^ n = (2 ^ n / c) * δ := by
    rw [mul_pow, hp]
    field_simp

  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_mul (by positivity)]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thin_annulus_norm_of_translated_sphere_bound {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ F : Space n → ℂ,
      Measurable F → ∀ B : ℝ≥0∞,
      (∀ v : Space n, eLpNorm (fun ω ↦ F (ω + v)) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B) →
      eLpNorm F (ENNReal.ofReal p) (volume.restrict (sphericalAnnulus δ)) ≤
        A * ENNReal.ofReal δ ^ (1 / p) * B := by
  obtain ⟨c, hc, HC⟩ := sphere_thickening_norm hn
  let A := (ENNReal.ofReal (2 ^ n / c) * volume (ball (0 : Space n) 1)) ^ (1 / p)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne)
  refine ⟨A, hA, ?_⟩
  intro δ hδ hδhalf F hF B hB
  have H := HC δ hδ hδhalf F hF p hp B hB
  rwa [thin_annulus_scale hn hc hδ, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2063

noncomputable section WrapFile2064
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_thin_annulus (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Space n → ℂ,
      Measurable f → Integrable f → (∀ x, R < ‖x‖ → f x = 0) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal (restrictionInputExponent n))
        (volume.restrict (sphericalAnnulus δ)) ≤
      C * ENNReal.ofReal δ ^ (1 / restrictionInputExponent n) * ENNReal.ofReal (R ^ ε) *
        eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume := by
  have hp : 0 < restrictionInputExponent n := lt_trans zero_lt_one (restrictionInputExponent_bounds hn).1
  obtain ⟨A, hA, HA⟩ := thin_annulus_norm_of_translated_sphere_bound (by omega : 1 ≤ n) hp
  obtain ⟨B, hB, HB⟩ := localSmoothing_local_restriction_translated hls hn hε
  refine ⟨A * B, ENNReal.mul_ne_top hA hB, ?_⟩
  intro R hR f hfm hfi hfs δ hδ hδhalf
  have H := HA δ hδ hδhalf (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (continuous_angularFourier hfi).measurable
    (B * ENNReal.ofReal (R ^ ε) * eLpNorm f (ENNReal.ofReal (restrictionInputExponent n)) volume)
    (HB R hR f hfm hfi hfs)
  convert H using 1 ; ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2064

noncomputable section WrapFile2044
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem translatedFrequencyBump_product_decay {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (Space n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ v w x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump f R v) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump g R w) ω) x‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_product_decay hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 ≤ a := by
    dsimp [a]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let If : ℝ := ∫ y : Space n, ‖f y‖ * (1 + ‖y‖) ^ a
  let Ig : ℝ := ∫ y : Space n, ‖g y‖ * (1 + ‖y‖) ^ a
  have hIf : 0 ≤ If := by dsimp [If]; positivity
  have hIg : 0 ≤ Ig := by dsimp [Ig]; positivity
  refine ⟨C * If * Ig, by positivity, ?_⟩
  intro R hR v w x
  have hR0 : 0 < R := by linarith
  obtain ⟨hfi, hf⟩ := translatedFrequencyBump_weight_bound f hR ha v
  obtain ⟨hgi, hg⟩ := translatedFrequencyBump_weight_bound g hR ha w
  have H := HC _ _ (integrable_translatedFrequencyBump f.integrable hR0 v)
    (integrable_translatedFrequencyBump g.integrable hR0 w) hfi hgi x
  apply H.trans
  have hIfR : 0 ≤ ∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a := by positivity
  have hIgR : 0 ≤ ∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a := by positivity
  simp only [neg_div]
  change C * (∫ y, ‖translatedFrequencyBump f R v y‖ * (1 + ‖y‖) ^ a) *
      (∫ y, ‖translatedFrequencyBump g R w y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) ≤ _
  calc
    _ ≤ C * ((R ^ n * R ^ a) * If) * ((R ^ n * R ^ a) * Ig) * (1 + ‖x‖) ^ (-a) := by
      gcongr
    _ = _ := by dsimp [a]; ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2044

noncomputable section WrapFile2048
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z ω ξ : Space n) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_eq {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    localizedFourierKernel u R z ω ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
        ((R ^ n : ℝ) : ℂ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ)) := by
  rw [localizedFourierKernel, angularFourier_translatedFrequencyBump u hR]
  simp only [Complex.real_smul, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Space n) :
    Continuous (fun p : Space n × Space n ↦ localizedFourierKernel u R z p.1 p.2) := by
  simp_rw [localizedFourierKernel_eq u hR]
  have hF := continuous_angularFourier u.integrable
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_localizedFourierKernel {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ = R ^ n * ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • (ω - ξ))‖ := by
  rw [localizedFourierKernel_eq u hR]
  simp [Complex.norm_exp, abs_of_pos hR]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem star_fourier_translatedFrequencyBump {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (ξ ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω) =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω := by
  rw [angularFourier_translatedFrequencyBump u hR]
  simp only [star_smul, star_trivial, hu]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_gram {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    {R : ℝ} (hR : 0 < R) (z w ξ η : Space n) :
    (∫ ω, localizedFourierKernel u R z ω ξ *
      star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) (w - z) := by
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [localizedFourierKernel, localizedFourierKernel, star_mul,
    star_fourier_translatedFrequencyBump u hu hR]
  have hstar : star (Complex.exp (-Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) := by
    simp [← Complex.exp_conj]
  rw [hstar]
  change _ = Complex.exp (Complex.I * ((inner ℝ (w - z) ω : ℝ) : ℂ)) * _
  rw [inner_sub_left, Complex.ofReal_sub]
  have hexp : Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((inner ℝ w ω : ℝ) : ℂ) - ((inner ℝ z ω : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Complex.exp (-Complex.I * ((inner ℝ z ω : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((inner ℝ w ω : ℝ) : ℂ))) *
      (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R ξ) ω *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier (translatedFrequencyBump u R η) ω) := by ring
    _ = _ := by rw [hexp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_gram_decay {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z w ξ η : Space n,
      ‖∫ ω, localizedFourierKernel u R z ω ξ *
        star (localizedFourierKernel u R w ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤
      C * (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
        (1 + dist z w) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, H⟩ := translatedFrequencyBump_product_decay hn u u
  refine ⟨C, hC, ?_⟩
  intro R hR z w ξ η
  rw [localizedFourierKernel_gram u hu (by linarith)]
  simpa only [dist_eq_norm, norm_sub_rev] using H R hR ξ η (w - z)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2048

noncomputable section WrapFile2051
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_eq_zero {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (h : R⁻¹ ≤ dist ω ξ) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hu, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, ← dist_eq_norm]
  have H := mul_le_mul_of_nonneg_left h hR.le
  rw [mul_inv_cancel₀ hR.ne'] at H
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_localizedFourierKernel_le_indicator {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) :
    ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω := by
  by_cases h : ω ∈ ball ξ R⁻¹
  · rw [indicator_of_mem h, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_localizedFourierKernel u hR]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hu (R • (ω - ξ))) (pow_nonneg hR.le n)
  · rw [indicator_of_notMem h, localizedFourierKernel_eq_zero u hs hR z ω ξ (by
      simpa only [mem_ball, not_lt] using h)]
    simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_localizedFourierKernel_le_ball {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    (μ : Measure (Space n)) {R : ℝ} (hR : 0 < R) (z ξ : Space n) :
    (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂μ) ≤
      ENNReal.ofReal (R ^ n) * μ (ball ξ R⁻¹) := by
  calc
    _ ≤ ∫⁻ ω, (ball ξ R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ω ∂μ :=
      lintegral_mono (enorm_localizedFourierKernel_le_indicator u hu hs hR z · ξ)
    _ = _ := by rw [lintegral_indicator measurableSet_ball]; simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_column {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ z ξ : Space n,
      (∫⁻ ω, ‖localizedFourierKernel u R z ω ξ‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, HC⟩ := sphere_ball_mass_upper hn
  refine ⟨C, hC, ?_⟩
  intro R hR z ξ
  have hp : R ^ n = R ^ (n - 1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have he : R ^ n * (C * (R⁻¹) ^ (n - 1)) = C * R := by
    rw [hp, inv_pow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (R ^ n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n (ball ξ R⁻¹) :=
      lintegral_localizedFourierKernel_le_ball u hu hs _ hR z ξ
    _ ≤ ENNReal.ofReal (R ^ n) * ENNReal.ofReal (C * (R⁻¹) ^ (n - 1)) :=
      mul_le_mul' le_rfl (HC R⁻¹ (inv_pos.mpr hR) ξ)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_row {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) :
    (∫⁻ ξ, ‖localizedFourierKernel u R z ω ξ‖ₑ) ≤ volume (ball (0 : Space n) 1) := by
  have hpoint (ξ : Space n) : ‖localizedFourierKernel u R z ω ξ‖ₑ ≤
      (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := by
    have H := enorm_localizedFourierKernel_le_indicator u hu hs hR z ω ξ
    by_cases h : ξ ∈ ball ω R⁻¹
    · have h' : ω ∈ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_mem h, indicator_of_mem h'] using H
    · have h' : ω ∉ ball ξ R⁻¹ := by simpa only [mem_ball, dist_comm] using h
      simpa only [indicator_of_notMem h, indicator_of_notMem h'] using H
  calc
    _ ≤ ∫⁻ ξ, (ball ω R⁻¹).indicator (fun _ ↦ ENNReal.ofReal (R ^ n)) ξ := lintegral_mono hpoint
    _ = ENNReal.ofReal (R ^ n) * volume (ball ω R⁻¹) := by
      rw [lintegral_indicator measurableSet_ball]; simp
    _ = volume (ball (0 : Space n) 1) := by
      rw [Measure.addHaar_ball_of_pos volume _ (inv_pos.mpr hR)]
      simp only [Space, finrank_euclideanSpace_fin]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le n), ← mul_pow,
        mul_inv_cancel₀ hR.ne', one_pow, ENNReal.ofReal_one, one_mul]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2051

noncomputable section WrapFile2053
open MeasureTheory Set
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem separated_decay_bound {a P D R N d : ℝ}
    (ha : 0 < a) (hP : P ≤ D * a) (hD : 1 ≤ D * a)
    (hR : 1 ≤ R) (hN : 1 ≤ N) (hsep : R ^ D * N ^ D ≤ d) :
    R ^ P * (1 + d) ^ (-a) ≤ N⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hN0 : 0 < N := by linarith
  have hd : 0 < d := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hN0 _)) hsep
  have hden : R ^ P * N ≤ (1 + d) ^ a := by
    calc
      _ ≤ R ^ (D * a) * N ^ (D * a) := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow_of_exponent_le hR hP
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hD
        · exact hN0.le
        · positivity
      _ = (R ^ D * N ^ D) ^ a := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
          ← Real.rpow_mul hN0.le]
      _ ≤ (1 + d) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha.le
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + d)]
  rw [← div_eq_mul_inv, ← one_div N,
    div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 + d) a) hN0, one_mul]
  exact hden

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_dimension_decay {n : ℕ} (hn : 2 ≤ n) {R N d : ℝ}
    (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hsep : R ^ ((16 : ℝ) * n) * N ^ ((16 : ℝ) * n) ≤ d) :
    (R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
      (1 + d) ^ (-((n : ℝ) - 1) / 2) ≤ N⁻¹ := by
  let a : ℝ := ((n : ℝ) - 1) / 2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hR0 : 0 < R := by linarith
  have hsq : (R ^ n * R ^ a) ^ 2 = R ^ (2 * ((n : ℝ) + a)) := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_add hR0, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hR0.le]
    congr 1
    ring
  simp only [neg_div]
  change (R ^ n * R ^ a) ^ 2 * (1 + d) ^ (-a) ≤ _
  rw [hsq]
  apply separated_decay_bound ha (D := 16 * n) _ _ hR hN hsep
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  · dsimp [a]
    nlinarith [sq_nonneg ((n : ℝ) - 2)]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2053

noncomputable section WrapFile2054
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) : ℂ :=
  localizedFourierKernel u R (z p.2.1) p.1 p.2.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_indexedLocalizedKernel {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (z : Fin N → Space n) :
    Measurable (indexedLocalizedKernel u R z) := by
  have hz : Measurable z := measurable_of_finite z
  have hF := (continuous_angularFourier u.integrable).measurable
  unfold indexedLocalizedKernel
  simp_rw [localizedFourierKernel_eq u hR]
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_indexedLocalizedKernel_le {n N : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) {R : ℝ} (hR : 0 < R)
    (z : Fin N → Space n) (p : Space n × (Fin N × Space n)) :
    ‖indexedLocalizedKernel u R z p‖ ≤ R ^ n := by
  rw [indexedLocalizedKernel, norm_localizedFourierKernel u hR]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hu _) (pow_nonneg hR.le n)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_diagonal_sum_le {N : ℕ} (i : Fin N) (f : Fin N → ℝ≥0∞)
    {A D : ℝ≥0∞} (hi : f i ≤ A) (hj : ∀ j, j ≠ i → f j ≤ D) :
    ∑ j, f j ≤ A + (N : ℝ≥0∞) * D := by
  have H (j : Fin N) : f j ≤ (if j = i then A else 0) + D := by
    by_cases h : j = i
    · subst j
      simpa only [ite_eq_left] using hi.trans (le_add_right le_rfl)
    · simpa only [ite_eq_right h, zero_add] using hj j h
  calc
    _ ≤ ∑ j, ((if j = i then A else 0) + D) := Finset.sum_le_sum (fun j _ ↦ H j)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_diagonal_gram_bound {n : ℕ} (hn : 1 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ z ξ : Space n,
      (∫⁻ η, ‖∫ ω, localizedFourierKernel u R z ω ξ *
        star (localizedFourierKernel u R z ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ₑ) ≤
      volume (ball (0 : Space n) 1) * ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, HC⟩ := localizedFourierKernel_column hn u hu hs
  refine ⟨C, hC, ?_⟩
  intro R hR z ξ
  exact lintegral_gramKernel_le_of_row_column volume (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (continuous_localizedFourierKernel u hR z).measurable
    (localizedFourierKernel_row u hu hs hR z) (HC R hR z) ξ

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2054

noncomputable section WrapFile2055
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedLocalizedKernel_gram_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), SFinite ν → ν ≤ volume → ∀ x : Fin N × Space n,
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤
        volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) +
          ENNReal.ofReal B * ν univ := by
  obtain ⟨A, hA, HA⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨B, hB, HB⟩ := localizedFourierKernel_gram_decay (by omega : 1 ≤ n) u hr
  refine ⟨A, B, hA, hB, ?_⟩
  intro N R hR z hsep ν hνfinite hν x
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.1.isLt)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt x.1.isLt)
  have hNm : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let K := indexedLocalizedKernel u R z
  have hK : Measurable K := measurable_indexedLocalizedKernel u hR0 z
  have hG : Measurable (fun y : Fin N × Space n ↦ ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, y)‖ₑ) := by
    have := measurable_gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hK
    fun_prop
  rw [lintegral_prod _ hG.aemeasurable, lintegral_count, tsum_fintype]
  have hdiag : (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (x.1, η))‖ₑ ∂ν) ≤
      volume (ball (0 : Space n) 1) * ENNReal.ofReal (A * R) := by
    have hrow (ω : Space n) : (∫⁻ η, ‖localizedFourierKernel u R (z x.1) ω η‖ₑ ∂ν) ≤
        volume (ball (0 : Space n) 1) :=
      (lintegral_mono' hν le_rfl).trans (localizedFourierKernel_row u hu hs hR0 (z x.1) ω)
    exact lintegral_gramKernel_le_of_row_column ν (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
      (K := fun p : Space n × Space n ↦ localizedFourierKernel u R (z x.1) p.1 p.2)
      (continuous_localizedFourierKernel u hR0 (z x.1)).measurable hrow (HA R hR0 (z x.1)) x.2
  have hoff (j : Fin N) (hj : j ≠ x.1) :
      (∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) ≤
      ENNReal.ofReal (B / N) * ν univ := by
    calc
      _ ≤ ∫⁻ _η : Space n, ENNReal.ofReal (B / N) ∂ν := by
        apply lintegral_mono
        intro η
        dsimp only
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have H := HB R hR (z x.1) (z j) x.2 η
        have hsep' : R ^ ((16 : ℝ) * n) * (N : ℝ) ^ ((16 : ℝ) * n) ≤ dist (z x.1) (z j) := by
          rw [show (16 : ℝ) * n = ((16 * n : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast, Real.rpow_natCast]
          exact hsep x.1 j (Ne.symm hj)
        have Hd := sparse_dimension_decay hn hR hNm hsep'
        change ‖∫ ω, localizedFourierKernel u R (z x.1) ω x.2 *
          star (localizedFourierKernel u R (z j) ω η) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n‖ ≤ B / N
        apply H.trans
        calc
          _ = B * ((R ^ n * R ^ (((n : ℝ) - 1) / 2)) ^ 2 *
            (1 + dist (z x.1) (z j)) ^ (-((n : ℝ) - 1) / 2)) := by ring
          _ ≤ B * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left Hd hB
          _ = _ := by rw [div_eq_mul_inv]
      _ = _ := lintegral_const _
  have Hsum := finite_diagonal_sum_le x.1
    (fun j ↦ ∫⁻ η, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) K (x, (j, η))‖ₑ ∂ν) hdiag hoff
  apply Hsum.trans
  have hscale : (N : ℝ≥0∞) * ENNReal.ofReal (B / N) = ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  rw [← mul_assoc, hscale]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2055

noncomputable section WrapFile2058
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_integralKernel_bound {n : ℕ} (hn : 2 ≤ n)
    (u : SchwartzMap (Space n) ℂ)
    (hu : ∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1)
    (hr : ∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {V : ℝ≥0∞} (hV : V ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∀ z : Fin N → Space n,
      (∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) →
      ∀ ν : Measure (Space n), IsFiniteMeasure ν → ν ≤ volume → ν univ ≤ V →
      ∀ f : Fin N × Space n → ℂ, Measurable f → Integrable f (Measure.count.prod ν) →
      eLpNorm (integralKernel (Measure.count.prod ν) (indexedLocalizedKernel u R z) f)
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal R ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) (Measure.count.prod ν) := by
  obtain ⟨a, ha, Ha⟩ := localizedFourierKernel_column (by omega : 1 ≤ n) u hu hs
  obtain ⟨b, d, hb, hd, Hb⟩ := indexedLocalizedKernel_gram_bound hn u hu hr hs
  let E := volume (ball (0 : Space n) 1) * ENNReal.ofReal b + ENNReal.ofReal d * V
  let Q := ENNReal.ofReal a * ENNReal.ofReal (p / (p - 1)) + E * ENNReal.ofReal (p / (2 - p))
  let C := 2 * Q ^ (1 / p)
  have hE : E ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
    (measure_ball_lt_top : volume (ball (0 : Space n) 1) < ⊤).ne ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩
  have hQ : Q ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top⟩
  refine ⟨C, ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ), ?_⟩
  intro N R hR z hsep ν hνfinite hν hνV f hfm hfi
  let := hνfinite
  have hR0 : 0 < R := by linarith
  have hRE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hR
  have hcol (x : Fin N × Space n) :
      (∫⁻ ω, ‖indexedLocalizedKernel u R z (ω, x)‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal a * ENNReal.ofReal R := by
    simpa only [indexedLocalizedKernel, ENNReal.ofReal_mul ha.le] using Ha R hR0 (z x.1) x.2
  have hgram (x : Fin N × Space n) :
      (∫⁻ y, ‖gramKernel (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (indexedLocalizedKernel u R z) (x, y)‖ₑ
        ∂(Measure.count.prod ν)) ≤ E * ENNReal.ofReal R := by
    apply (Hb N R hR z hsep ν inferInstance hν x).trans
    rw [ENNReal.ofReal_mul hb.le]
    dsimp [E]
    rw [add_mul, mul_assoc]
    apply add_le_add le_rfl
    calc
      _ ≤ ENNReal.ofReal d * V := mul_le_mul' le_rfl hνV
      _ ≤ (ENNReal.ofReal d * V) * ENNReal.ofReal R := by
        simpa only [mul_one] using mul_le_mul' (le_rfl : ENNReal.ofReal d * V ≤ _) hRE
  have H := eLpNorm_integralKernel_le (Measure.count.prod ν) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (measurable_indexedLocalizedKernel u hR0 z) (pow_nonneg hR0.le n)
    (norm_indexedLocalizedKernel_le u hu hR0 z) hcol hgram hfm hfi hp hp2
  have he : (ENNReal.ofReal a * ENNReal.ofReal R) * ENNReal.ofReal (p / (p - 1)) +
      (E * ENNReal.ofReal R) * ENNReal.ofReal (p / (2 - p)) = Q * ENNReal.ofReal R := by
    dsimp [Q]
    ring
  rw [he, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at H
  simpa only [C, mul_assoc] using H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2058

noncomputable section WrapFile2066
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_finite_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {N : ℕ} {f : Fin N × X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) =
      (∑ i : Fin N, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
  have hi (i : Fin N) : eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ^ p =
      ∫⁻ x, ‖f (i, x)‖ₑ ^ p ∂μ := by
    have hfi : Measurable (fun x ↦ f (i, x)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
      hfi.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simp_rw [hi]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    lintegral_prod _ (by fun_prop), lintegral_count, tsum_fintype]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_finite_family_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {N : ℕ} {f : Fin N × X → ℂ}
    (hf : Measurable f) {p : ℝ} (hp : 0 < p) (b : Fin N → ℝ≥0∞) (D : ℝ≥0∞)
    (h : ∀ i, eLpNorm (fun x ↦ f (i, x)) (ENNReal.ofReal p) μ ≤ D * b i) :
    eLpNorm f (ENNReal.ofReal p) (Measure.count.prod μ) ≤
      D * (∑ i, b i ^ p) ^ (1 / p) := by
  rw [eLpNorm_finite_prod μ hf hp]
  calc
    _ ≤ (∑ i, (D * b i) ^ p) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (h i) hp.le)
    _ = (D ^ p * ∑ i, b i ^ p) ^ (1 / p) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [Finset.mul_sum]
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2066

noncomputable section WrapFile2059
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_mul_schwartz {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) (ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x * u x) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (ω - ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  have H := angularFourier_mul_angularInverse hf (integrable_angularFourier_schwartz u) ω
  simp only [angularInverse_angularFourier_schwartz] at H
  rw [H]
  apply congrArg (((((2 * Real.pi) ^ n)⁻¹ : ℝ)) • ·)
  have he := integral_sub_left_eq_self
    (fun ξ : Space n ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (ω - ξ)) volume ω
  simpa only [sub_sub_cancel] using he.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ) {R : ℝ} (hR : 0 < R)
    (z ω : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ, localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  let v := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR.ne') u
  have hv (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier v ξ =
      (R ^ n : ℝ) • OAI.Analysis.Fourier.LocalSmoothing.angularFourier u (R • ξ) := by
    change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ u (R⁻¹ • x)) ξ = _
    rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_dilate u (inv_pos.mpr hR)]
    simp only [inv_inv, inv_pow]
  have H := angularFourier_translate (fun x ↦ f x * v x) z ω
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω = _ at H
  rw [H, angularFourier_mul_schwartz hf v]
  simp_rw [hv, localizedFourierKernel_eq u hR, Complex.real_smul]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2059

noncomputable section WrapFile2068
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_balls_disjoint {n N : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 1 ≤ R)
    (z : Fin N → Space n)
    (hsep : ∀ i j, i ≠ j → R ^ (16 * n) * (N : ℝ) ^ (16 * n) ≤ dist (z i) (z j)) :
    Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)) := by
  intro i j hij
  have hN : 2 ≤ N := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 ≤ 16 * n := by omega
  have hpowR : R ≤ R ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ hR hD
  have hpowN : (N : ℝ) ≤ (N : ℝ) ^ (16 * n) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ N) hD
  have hdist : 2 * R ≤ dist (z i) (z j) := by
    apply le_trans _ (hsep i j hij)
    nlinarith [mul_le_mul hpowR hpowN (by linarith : (0 : ℝ) ≤ N) (by positivity : 0 ≤ R ^ (16 * n))]
  rw [Set.disjoint_left]
  intro x hxi hxj
  have H := dist_triangle (z i) x (z j)
  have hxi' : dist (z i) x < R := by simpa only [mem_ball, dist_comm] using hxi
  have hxj' : dist x (z j) < R := hxj
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_ball_indicators_eq {n N : ℕ} (z : Fin N → Space n) (R : ℝ)
    (hd : Pairwise (fun i j ↦ Disjoint (ball (z i) R) (ball (z j) R)))
    (f : Space n → ℂ) (hs : ∀ x, (∀ i, x ∉ ball (z i) R) → f x = 0) (x : Space n) :
    ∑ i, (ball (z i) R).indicator f x = f x := by
  classical
  by_cases hex : ∃ i, x ∈ ball (z i) R
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hi f
    · intro j hj hji
      exact indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi) f
    · simp
  · have hh : ∀ i, x ∉ ball (z i) R := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), Finset.sum_const_zero, hs x hh]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_indicator_enorm_rpow_le {X : Type*} {N : ℕ} (s : Fin N → Set X)
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) (f : X → ℂ)
    {p : ℝ} (hp : 0 < p) (x : X) :
    ∑ i, ‖(s i).indicator f x‖ₑ ^ p ≤ ‖f x‖ₑ ^ p := by
  classical
  by_cases hex : ∃ i, x ∈ s i
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j hj hji
      rw [indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd hji) h hi), enorm_zero,
        ENNReal.zero_rpow_of_pos hp]
    · simp
  · have hh : ∀ i, x ∉ s i := by simpa only [not_exists] using hex
    simp only [indicator_of_notMem (hh _), enorm_zero, ENNReal.zero_rpow_of_pos hp,
      Finset.sum_const_zero]
    exact bot_le

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2068

noncomputable section WrapFile2065
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_annulus_width {R : ℝ} (hR : 1 ≤ R) :
    0 < (2 * R)⁻¹ ∧ (2 * R)⁻¹ ≤ 1 / 2 := by
  constructor
  · positivity
  · rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 2 * R)).mpr
    nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalAnnulus_subset_closedBall {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1) :
    sphericalAnnulus (n := n) δ ⊆ closedBall 0 2 := by
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right]
  change |‖ξ‖ - 1| ≤ δ at hξ
  have H := (abs_le.mp hξ).2
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_zero_off_annulus {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω ξ : Space n) (hω : ‖ω‖ = 1)
    (hξ : ξ ∉ sphericalAnnulus ((2 * R)⁻¹)) :
    localizedFourierKernel u R z ω ξ = 0 := by
  rw [localizedFourierKernel_eq u hR, hs, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hd : |‖ξ‖ - 1| ≤ ‖ω - ξ‖ := by
    simpa only [hω, norm_sub_rev] using abs_norm_sub_norm_le ξ ω
  have hx : (2 * R)⁻¹ < |‖ξ‖ - 1| := by
    simpa only [sphericalAnnulus, Set.mem_ofPred_eq, not_le] using hξ
  have he : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by field_simp
  have H := mul_lt_mul_of_pos_left (hx.trans_le hd) hR
  rw [he] at H
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localizedFourierKernel_annulus_reconstruction {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (u : SchwartzMap (Space n) ℂ)
    (hs : ∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0)
    {R : ℝ} (hR : 0 < R) (z ω : Space n) (hω : ‖ω‖ = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z) * u (R⁻¹ • (x - z))) ω =
      (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
        ∫ ξ in sphericalAnnulus ((2 * R)⁻¹),
          localizedFourierKernel u R z ω ξ * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  rw [localizedFourierKernel_reconstruction hf u hR z ω]
  congr 1
  rw [← integral_indicator (measurableSet_sphericalAnnulus _)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  by_cases hξ : ξ ∈ sphericalAnnulus ((2 * R)⁻¹)
  · rw [indicator_of_mem hξ]
  · rw [indicator_of_notMem hξ, localizedFourierKernel_zero_off_annulus u hs hR z ω ξ hω hξ,
      zero_mul]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2065
