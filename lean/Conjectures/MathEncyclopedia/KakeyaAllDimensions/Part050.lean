import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.LinearAlgebra.Trace
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part034
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part035
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part036
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part037
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part038
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part039

noncomputable section WrapFile0500
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory
open scoped ContDiff
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianDerivativeOrder (d : ℕ) : ℕ := 2 * (d + 3)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_gaussianForwardSymbol {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) :
    tsupport (gaussianForwardSymbol j ρ χ h L W) ⊆ tsupport ρ := by
  apply closure_minimal _ (isClosed_tsupport ρ)
  intro η hη
  by_contra hn
  have hz : ρ η = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
  apply hη
  simp [gaussianForwardSymbol, gaussianForwardCore, radialAngularCutoff, hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_gaussianInverseSymbol {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) :
    tsupport (gaussianInverseSymbol ρ χ h L W) ⊆ tsupport ρ := by
  apply closure_minimal _ (isClosed_tsupport ρ)
  intro η hη
  by_contra hn
  have hz : ρ η = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
  apply hη
  simp [gaussianInverseSymbol, gaussianInverseCore, radialAngularCutoff, hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_order_smoothing_majorant {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (B h : ℝ),
      ContDiff ℝ (2 * (d + 3) : ℕ) b → tsupport b ⊆ S → 0 ≤ B →
      (∀ j ≤ 2 * (d + 3), ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B) → 0 < h →
      ∀ x, ‖scaledInverseKernel b h x‖ ≤ K * B * OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  let K := (2 ^ (2 * (d + 3)) * (1 + 2 ^ (2 * (d + 3)) * (2 * (d + 3) + 1)) *
    volume.real S) / OAI.Analysis.Calculus.Current.kernelConstant d
  refine ⟨K, div_nonneg (by positivity) (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le, ?_⟩
  intro b B h hb hs hB hd hh x
  exact finite_order_kernel_le_smoothing hS hb hs hB hd hh x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardKernel_bound_at_scale {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ r : ℝ, 0 < r → ∀ x,
      ‖scaledInverseKernel (gaussianForwardSymbol j ρ χ h L W) r x‖ ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d r x := by
  obtain ⟨A, hA, ha⟩ := gaussianForwardSymbol_jets j hρ hcρ hχ hcχ hpos w₀ (gaussianDerivativeOrder d)
  obtain ⟨K, hK, hk⟩ := finite_order_smoothing_majorant hcρ
  refine ⟨K * A, mul_nonneg hK hA, ?_⟩
  intro W hW h hh L hL r hr x
  let B := A * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hderiv : ∀ n ≤ 2 * (d + 3), ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianForwardSymbol j ρ χ h L W) η‖ ≤ B := by
    intro n hn η
    have hnM : n ≤ gaussianDerivativeOrder d := by dsimp [gaussianDerivativeOrder]; omega
    apply (ha W hW h hh L hL n hnM η).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hL
    have hc : (n : ℝ) ≤ gaussianDerivativeOrder d := by exact_mod_cast hnM
    linarith
  have hsmooth : ContDiff ℝ (2 * (d + 3) : ℕ) (gaussianForwardSymbol j ρ χ h L W) := by
    unfold gaussianForwardSymbol
    exact ((contDiff_gaussianForwardCore j hρ hχ hpos (L := L) (by linarith) W).const_smul
      ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2))).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((2 * (d + 3) : ℕ) : ℕ∞) ≤ ⊤))
  have hb := hk _ B r hsmooth (tsupport_gaussianForwardSymbol j ρ χ h L W) hB hderiv hr x
  simpa only [B, mul_assoc] using hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianInverseKernel_bound_at_scale {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW → ∀ r : ℝ, 0 < r → ∀ x,
      ‖scaledInverseKernel (gaussianInverseSymbol ρ χ h L W) r x‖ ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d r x := by
  obtain ⟨A, hA, ha⟩ := gaussianInverseSymbol_jets hρ hcρ hχ hcχ hpos hv Rχ RW hsupp (gaussianDerivativeOrder d)
  obtain ⟨K, hK, hk⟩ := finite_order_smoothing_majorant hcρ
  refine ⟨K * A, mul_nonneg hK hA, ?_⟩
  intro W hW h hh L hL hRW r hr x
  let B := A * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hderiv : ∀ n ≤ 2 * (d + 3), ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianInverseSymbol ρ χ h L W) η‖ ≤ B := by
    intro n hn η
    have hnM : n ≤ gaussianDerivativeOrder d := by dsimp [gaussianDerivativeOrder]; omega
    apply (ha W hW h hh L hL hRW n hnM η).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hL
    have hc : (n : ℝ) ≤ gaussianDerivativeOrder d := by exact_mod_cast hnM
    linarith
  have hsmooth : ContDiff ℝ (2 * (d + 3) : ℕ) (gaussianInverseSymbol ρ χ h L W) := by
    unfold gaussianInverseSymbol
    exact ((contDiff_gaussianInverseCore hρ hχ hpos hv (L := L) (by linarith) W hW).const_smul
      (h ^ d * L ^ ((d : ℝ) / 2))).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((2 * (d + 3) : ℕ) : ℕ∞) ≤ ⊤))
  have hb := hk _ B r hsmooth (tsupport_gaussianInverseSymbol ρ χ h L W) hB hderiv hr x
  simpa only [B, mul_assoc] using hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0500

noncomputable section WrapFile0503
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set
open scoped ContDiff
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianForwardAngularKernel_bound {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ x,
      ‖scaledInverseKernel (gaussianForwardSymbol j ρ χ h L W) (2 * Real.pi * h) x‖ ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  obtain ⟨A, hA, ha⟩ := gaussianForwardKernel_bound_at_scale j hρ hcρ hχ hcχ hpos w₀
  refine ⟨A * (2 * Real.pi) ^ (2 * (d + 3)), by positivity, ?_⟩
  intro W hW h hh L hL x
  have hb := ha W hW h hh L hL (2 * Real.pi * h) (by positivity) x
  apply hb.trans
  have hc := mul_le_mul_of_nonneg_left (smoothingKernel_two_pi hh x)
    (show 0 ≤ A * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2) by positivity)
  convert hc using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianInverseAngularKernel_bound {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW → ∀ x,
      ‖scaledInverseKernel (gaussianInverseSymbol ρ χ h L W) (2 * Real.pi * h) x‖ ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  obtain ⟨A, hA, ha⟩ := gaussianInverseKernel_bound_at_scale hρ hcρ hχ hcχ hpos hv Rχ RW hsupp
  refine ⟨A * (2 * Real.pi) ^ (2 * (d + 3)), by positivity, ?_⟩
  intro W hW h hh L hL hRW x
  have hb := ha W hW h hh L hL hRW (2 * Real.pi * h) (by positivity) x
  apply hb.trans
  have hc := mul_le_mul_of_nonneg_left (smoothingKernel_two_pi hh x)
    (show 0 ≤ A * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2) by positivity)
  convert hc using 1 ; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0503

noncomputable section WrapFile0505
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set
open scoped ContDiff
open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteMultiplier_sq_bound {d : ℕ} {ι : Type*} [Fintype ι]
    {b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    {r h C : ℝ} (hr : 0 < r) (hh : 0 < h) (hC : 0 ≤ C)
    (hK : ∀ y, ‖scaledInverseKernel b r y‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y)
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖finiteWave ξ (fun i => b (r • ξ i) * a i) x‖ ^ 2 ≤ C ^ 2 * smoothedSquare h (finiteWave ξ a) x := by
  have hh := convolution_sq_le_smoothedSquare hh (continuous_finiteWave ξ a).measurable
    (norm_finiteWave_le ξ a) hC hK x
  rwa [scaledKernel_finiteWave hb hc hr ξ a x] at hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gaussianWaveOutput {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ) (h L : ℝ)
    (W : TransverseSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave ξ (fun i => gaussianForwardSymbol j ρ χ h L W ((2 * Real.pi * h) • ξ i) * a i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianWaveOutput_sq_bound {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ {ι : Type} [Fintype ι],
      ∀ (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d),
      ‖gaussianWaveOutput j ρ χ h L W ξ a x‖ ^ 2 ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 *
          smoothedSquare h (finiteWave ξ a) x := by
  obtain ⟨C, hC, hkernel⟩ := gaussianForwardAngularKernel_bound j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL ι _ ξ a x
  have hb : ContDiff ℝ ∞ (gaussianForwardSymbol j ρ χ h L W) := by
    unfold gaussianForwardSymbol
    exact (contDiff_gaussianForwardCore j hρ hχ hpos (L := L) (by linarith) W).const_smul
      ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2))
  have hc : HasCompactSupport (gaussianForwardSymbol j ρ χ h L W) :=
    hcρ.of_isClosed_subset (isClosed_tsupport _) (tsupport_gaussianForwardSymbol j ρ χ h L W)
  exact finiteMultiplier_sq_bound hb hc (by positivity) hh (by positivity)
    (hkernel W hW h hh L hL) ξ a x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_one_mem_tsupport {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} {s : ℝ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (h : radialAngularCutoff ρ χ s η = 1) : η ∈ tsupport ρ := by
  apply subset_tsupport
  intro hz
  simp [radialAngularCutoff, hz] at h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianWaveOutput_recovery {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L) (W : TransverseSpace d) (hW : ‖W‖ ≤ 1)
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) ((2 * Real.pi * h) • ξ i) = 1)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (∫ y, scaledInverseKernel (gaussianInverseSymbol ρ χ h L W) (2 * Real.pi * h) (x - y) *
      gaussianWaveOutput 0 ρ χ h L W ξ a y) = finiteWave ξ a x := by
  have hb : ContDiff ℝ ∞ (gaussianInverseSymbol ρ χ h L W) := by
    unfold gaussianInverseSymbol
    exact (contDiff_gaussianInverseCore hρ hχ hpos hv (L := L) (by linarith) W hW).const_smul
      (h ^ d * L ^ ((d : ℝ) / 2))
  have hc : HasCompactSupport (gaussianInverseSymbol ρ χ h L W) :=
    hcρ.of_isClosed_subset (isClosed_tsupport _) (tsupport_gaussianInverseSymbol ρ χ h L W)
  unfold gaussianWaveOutput
  rw [scaledKernel_finiteWave hb hc (by positivity)]
  unfold finiteWave
  apply Finset.sum_congr rfl
  intro i _
  have hη := cutoff_one_mem_tsupport (hcut i)
  have he := gaussian_symbols_recover ρ χ (h := h) (L := L) hh (by linarith) W ((2 * Real.pi * h) • ξ i)
    (hpos _ hη) (gaussianB0_pos_of_small hW (hv _ hη)).ne'
  rw [hcut i, one_pow] at he
  have hc' : gaussianInverseSymbol ρ χ h L W ((2 * Real.pi * h) • ξ i) *
      (gaussianForwardSymbol 0 ρ χ h L W ((2 * Real.pi * h) • ξ i) * a i) = a i := by
    calc
      _ = (gaussianForwardSymbol 0 ρ χ h L W ((2 * Real.pi * h) • ξ i) *
        gaussianInverseSymbol ρ χ h L W ((2 * Real.pi * h) • ξ i)) * a i := by ring
      _ = a i := by rw [he, one_mul]
  exact congrArg (fun z : ℂ => z * planeWave (ξ i) x) hc'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem gaussianWaveOutput_inverse_sq_bound {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW →
      ∀ {ι : Type} [Fintype ι] (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ),
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) ((2 * Real.pi * h) • ξ i) = 1) →
      ∀ x x' : OAI.Analysis.Calculus.Current.SpatialSpace d, ‖x - x'‖ ≤ h →
      ‖finiteWave ξ a x‖ ^ 2 ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) ^ 2 *
          3 ^ (d + 3) * smoothedSquare h (gaussianWaveOutput 0 ρ χ h L W ξ a) x' := by
  obtain ⟨C, hC, hkernel⟩ := gaussianInverseAngularKernel_bound hρ hcρ hχ hcχ hpos hv Rχ RW hsupp
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL hRW ι _ ξ a hcut x x' hdist
  have hm : Measurable (gaussianWaveOutput 0 ρ χ h L W ξ a) :=
    (continuous_finiteWave ξ _).measurable
  have hb := convolution_sq_le_nearby_smoothedSquare hh hm (norm_finiteWave_le ξ _)
    (by positivity : 0 ≤ C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2))
    (hkernel W hW h hh L hL hRW) hdist
  rwa [gaussianWaveOutput_recovery hρ hcρ hχ hpos hv hh hL W hW ξ a hcut x] at hb

end OAI.Analysis.PDE.Concentration
end
end WrapFile0505

noncomputable section WrapFile0554
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateDivergence {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ F x (Pi.single i 1)) i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateDivergence_eq_trace {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    coordinateDivergence F x = LinearMap.trace ℝ (Fin m → ℝ) (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m))]
  simp [coordinateDivergence, Matrix.trace]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateDivergence_eq_components {m : ℕ}
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F x) :
    coordinateDivergence F x = ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
    hF.hasFDerivAt).fderiv
  exact (congrArg (fun D : (Fin m → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) h).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def linearPiola {m : ℕ} (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) : (Fin m → ℝ) → (Fin m → ℝ) :=
  L.symm ∘ F ∘ L

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateDivergence_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F (L x)) :
    coordinateDivergence (linearPiola L F) x = coordinateDivergence F (L x) := by
  have hd := L.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hF.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt)
  have he : fderiv ℝ (linearPiola L F) x =
      L.symm.toContinuousLinearMap.comp ((fderiv ℝ F (L x)).comp L.toContinuousLinearMap) :=
    hd.fderiv
  rw [coordinateDivergence_eq_trace, coordinateDivergence_eq_trace]
  rw [he]
  exact LinearMap.trace_conj' (fderiv ℝ F (L x)).toLinearMap L.symm.toLinearEquiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (linearPiola L F) :=
  L.symm.contDiff.comp (hF.comp L.contDiff)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_fderiv_coordinate_mul {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (x v : Fin m → ℝ) :
    (∑ i, fderiv ℝ f x (Pi.single i 1) * v i) = fderiv ℝ f x v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = fderiv ℝ f x (∑ i, v i • Pi.single i 1) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg (fderiv ℝ f x) hv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_linearPiola_normal {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) (F : (Fin m → ℝ) → (Fin m → ℝ))
    {r : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hr : DifferentiableAt ℝ r (L x)) :
    fderiv ℝ (r ∘ L) x (linearPiola L F x) = fderiv ℝ r (L x) (F (L x)) := by
  have hd : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap :=
    (hr.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hd]
  simp [linearPiola, Function.comp_def]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_comp_equiv_ne_zero {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {r : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hr : DifferentiableAt ℝ r (L x))
    (hne : fderiv ℝ r (L x) ≠ 0) : fderiv ℝ (r ∘ L) x ≠ 0 := by
  have hd : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap :=
    (hr.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
  intro hz
  apply hne
  ext v
  have hh := congrArg (fun D : (Fin m → ℝ) →L[ℝ] ℝ => D (L.symm v)) (hd.symm.trans hz)
  simpa using hh

end OAI.Analysis.PDE.Concentration
end
end WrapFile0554

noncomputable section WrapFile0555
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_divergence_parallelepiped_sublevel_zero {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (hF : ContDiff ℝ 1 F)
    {r : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ L '' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → fderiv ℝ r x (F x) = 0)
    (hface : ∀ i, ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (r (L (i.insertNth (b i) y)) = r (L (i.insertNth (a i) y)) ∧
        linearPiola L F (i.insertNth (b i) y) i =
          linearPiola L F (i.insertNth (a i) y) i) ∨
      (0 ≤ r (L (i.insertNth (b i) y)) ∧ 0 ≤ r (L (i.insertNth (a i) y))) ∨
      (linearPiola L F (i.insertNth (b i) y) i = 0 ∧
        linearPiola L F (i.insertNth (a i) y) i = 0)) :
    (∫ x in L '' Icc a b ∩ {x | r x < 0}, coordinateDivergence F x) = 0 := by
  let G := linearPiola L F
  have hG : ContDiff ℝ 1 G := contDiff_linearPiola L hF
  have hrL : ContDiff ℝ 2 (r ∘ L) := hr.comp L.contDiff
  have hbase := OAI.Analysis.PDE.Green.integral_divergence_cell_sublevel_zero a b hab (fun i x => G x i)
    (fun i => (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp hG)
    hrL (by
      intro x hx hz
      exact fderiv_comp_equiv_ne_zero L (hr.differentiable (by norm_num) _)
        (hrne _ (mem_image_of_mem L hx) hz))
    (by
      intro x hx
      rw [sum_fderiv_coordinate_mul, fderiv_linearPiola_normal L F
        (hr.differentiable (by norm_num) _)]
      exact hzero _ hx) hface
  have hbzero : (∫ x in Icc a b ∩ {x | r (L x) < 0}, coordinateDivergence F (L x)) = 0 := by
    convert hbase using 1
    apply setIntegral_congr_fun
      (measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet))
    intro x hx
    dsimp only
    rw [← coordinateDivergence_linearPiola L (hF.differentiable (by norm_num) _)]
    exact coordinateDivergence_eq_components (hG.differentiable (by norm_num) _)
  have hset : L '' (Icc a b ∩ {x | r (L x) < 0}) = L '' Icc a b ∩ {x | r x < 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
      exact ⟨mem_image_of_mem L hx, hrx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hrx⟩
      exact ⟨x, ⟨hx, hrx⟩, rfl⟩
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap)
    (s := Icc a b ∩ {x | r (L x) < 0})
    (measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet))
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn (coordinateDivergence F)
  rw [← hset, hJ]
  simp only [smul_eq_mul]
  rw [integral_const_mul, hbzero, mul_zero]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0555

noncomputable section WrapFile0556
noncomputable section
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linearPiola_add_period {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (v : Fin m → ℝ)
    (hF : ∀ x, F (x + L v) = F x) (x : Fin m → ℝ) :
    linearPiola L F (x + v) = linearPiola L F x := by
  simp [linearPiola, Function.comp_def, map_add, hF]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem insertNth_eq_add_single {m : ℕ} (i : Fin (m + 1)) (a b : ℝ) (y : Fin m → ℝ) :
    (i.insertNth b y : Fin (m + 1) → ℝ) = i.insertNth a y + Pi.single i (b - a) := by
  have h := Fin.insertNth_sub_same (α := fun _ => ℝ) i b a y
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parallelepiped_face_match_of_periodic {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (r : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (a b : ℝ)
    (hF : ∀ x, F (x + L (Pi.single i (b - a))) = F x)
    (hr : ∀ x, r (x + L (Pi.single i (b - a))) = r x) (y : Fin m → ℝ) :
    r (L (i.insertNth b y)) = r (L (i.insertNth a y)) ∧
      linearPiola L F (i.insertNth b y) i = linearPiola L F (i.insertNth a y) i := by
  rw [insertNth_eq_add_single i a b y]
  exact ⟨by simpa only [map_add] using hr (L (i.insertNth a y)),
    congrFun (linearPiola_add_period L F _ hF _) i⟩

end OAI.Analysis.PDE.Concentration
end
end WrapFile0556

noncomputable section WrapFile1014
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_gradient_bound_from_barriers_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hFper : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ G : ℝ, 0 < G ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  obtain ⟨m, hm, hmin⟩ := exists_lattice_positive_lower e lat hC hr.continuous
    hrper hbounded hne hF.continuous.continuousOn hFper hFpos
  obtain ⟨U, hU, hFU⟩ := exists_lattice_norm_bound e lat hC hr.continuous
    hrper hbounded hF.continuous.continuousOn hFper
  obtain ⟨L, hL, hFL⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hF.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hFper.fderiv
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hr.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hrper.fderiv
  obtain ⟨R, hR, hrR⟩ := exists_lattice_norm_bound e lat hC hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (m / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro u hu huper huz hub hup hueq x hx
  have hbd (z) (hz : r z = 0) : ‖fderiv ℝ (fun w ↦ B₀ w + u w) z‖ ≤ A := by
    exact (boundary_gradient_norm_add_of_barriers (K := {y | r y ≤ 0})
      (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
      (hr.differentiable (by norm_num) z) (huz z hz) hz (hreg z hz)
      hb hbB (fun y (hy : y ∈ {y | r y ≤ 0}) ↦ hub y hy)
      (Eventually.of_forall (fun y ht ↦ show y ∈ {y | r y ≤ 0} from ht.le))).trans
        (add_le_add (hBD z hz.le) (mul_le_mul_of_nonneg_left (hrD z hz.le) hB))
  have hgrad : ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have := mul_nonpos_of_nonneg_of_nonpos hc hx
      linarith)
    intro v
    have hd (z) (hz : r z < 0) : |directionalDerivative F v z| ≤ L * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ F z) v).trans
        (mul_le_mul_of_nonneg_right (hFL z hz.le) (norm_nonneg v))
    have hbv (z) (hz : r z = 0) :
        |directionalDerivative (fun w ↦ B₀ w + u w) v z| ≤ A * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w ↦ B₀ w + u w) z) v).trans
        (mul_le_mul_of_nonneg_right (hbd z hz) (norm_nonneg v))
    have hv := quaternionic_gradient_estimate_lattice hn e lat hC (hB₀.add hu) hr
      (hF.differentiable (by norm_num)).differentiableOn hrper (hBper.add huper)
      hbounded hup hueq v hm hr₀ (mul_nonneg hL.le (norm_nonneg v))
      (fun z hz ↦ ⟨hmin z hz.le, (le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hFU z hz.le)⟩)
      hconvex hd hbv x hx
    change |directionalDerivative (fun z ↦ B₀ z + u z) v x| ≤ _
    convert hv using 1 ; dsimp [c] ; ring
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
end WrapFile1014

noncomputable section WrapFile1015
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_gradient_bound_from_bounded_densities_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hconvex : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∀ {m U L : ℝ}, 0 < m → 0 ≤ U → 0 ≤ L →
    ∃ G : ℝ, 0 < G ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) →
      (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G := by
  intro m U L hm hU hL
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hB₀.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hBper.fderiv
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_norm_bound e lat hC hr.continuous hrper hbounded
    (hr.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn hrper.fderiv
  obtain ⟨R, hR, hrR⟩ := exists_lattice_norm_bound e lat hC hr.continuous
    hrper hbounded hr.continuous.continuousOn hrper
  let A := D₀ + B * Dᵣ
  let c := L / (r₀ * (m / (2 * (U ^ 2 + 1))))
  have hB : 0 ≤ B := hb.trans hbB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨A + c * R + D₀ + 1, by positivity, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq x hx
  have hbd (z) (hz : r z = 0) : ‖fderiv ℝ (fun w ↦ B₀ w + u w) z‖ ≤ A := by
    exact (boundary_gradient_norm_add_of_barriers (K := {y | r y ≤ 0})
      (hB₀.differentiable (by norm_num) z) (hu.differentiable (by norm_num) z)
      (hr.differentiable (by norm_num) z) (huz z hz) hz (hreg z hz)
      hb hbB (fun y (hy : y ∈ {y | r y ≤ 0}) ↦ hub y hy)
      (Eventually.of_forall (fun y ht ↦ show y ∈ {y | r y ≤ 0} from ht.le))).trans
        (add_le_add (hBD z hz.le) (mul_le_mul_of_nonneg_left (hrD z hz.le) hB))
  have hgrad : ‖fderiv ℝ (fun z ↦ B₀ z + u z) x‖ ≤ A - c * r x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by
      have := mul_nonpos_of_nonneg_of_nonpos hc hx
      linarith)
    intro v
    have hd (z) (hz : r z < 0) : |directionalDerivative F v z| ≤ L * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ F z) v).trans
        (mul_le_mul_of_nonneg_right (hFL z hz.le) (norm_nonneg v))
    have hbv (z) (hz : r z = 0) :
        |directionalDerivative (fun w ↦ B₀ w + u w) v z| ≤ A * ‖v‖ := by
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun w ↦ B₀ w + u w) z) v).trans
        (mul_le_mul_of_nonneg_right (hbd z hz) (norm_nonneg v))
    have hv := quaternionic_gradient_estimate_lattice hn e lat hC (hB₀.add hu) hr
      (hF.differentiable (by norm_num)).differentiableOn hrper (hBper.add huper)
      hbounded hup hueq v hm hr₀ (mul_nonneg hL (norm_nonneg v))
      (fun z hz ↦ ⟨hmin z hz.le, hFU z hz.le⟩)
      hconvex hd hbv x hx
    change |directionalDerivative (fun z ↦ B₀ z + u z) v x| ≤ _
    convert hv using 1 ; dsimp [c] ; ring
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
end WrapFile1015

noncomputable section WrapFile1323
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace Filter
open scoped Topology

section Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldCommutator (A : E → E →L[ℝ] E) (f : E → ℝ) (T : E → E) (x : E) : ℝ :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    fderiv ℝ (fderiv ℝ f) x (A x b) (fderiv ℝ T x b) +
    fderiv ℝ (fderiv ℝ f) x b (fderiv ℝ T x (A x b)) +
    fderiv ℝ f x (fderiv ℝ (fderiv ℝ T) x (A x b) b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_eq_hessian_sum (A : E → E →L[ℝ] E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ellipticTrace A f x = ∑ i, fderiv ℝ (fderiv ℝ f) x
      (A x (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i) := by
  let b := stdOrthonormalBasis ℝ E
  change LinearMap.trace ℝ E ((A x).toLinearMap * (fderiv ℝ (gradient f) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient f) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hf]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_fieldDerivative (A : E → E →L[ℝ] E) {f : E → ℝ} {T : E → E}
    (hf : ContDiff ℝ 3 f) (hT : ContDiff ℝ 2 T) (x : E) :
    ellipticTrace A (fieldDerivative f T) x =
      ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative f (T x)) x + fieldCommutator A f T x := by
  rw [ellipticTrace_eq_hessian_sum A
      (contDiff_fieldDerivative hf hT (by norm_num)).contDiffAt,
    ellipticTrace_eq_hessian_sum A
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hf (by norm_num : (2 : WithTop ENat) + 1 ≤ 3) (T x)).contDiffAt]
  simp only [hessian_fieldDerivative hf hT, OAI.Analysis.PDE.Dirichlet.hessian_directionalDerivative hf, fieldCommutator,
    Finset.sum_add_distrib]
  ring

end Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_fieldDerivative_eq {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      =ᶠ[𝓝 x] f) :
    ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (fieldDerivative u T) x = fderiv ℝ f x (T x) / f x +
        fieldCommutator (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x := by
  rw [ellipticTrace_fieldDerivative _ hu hT,
    OAI.Analysis.PDE.Dirichlet.logRealOperator_linearization _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _),
    OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu (T x) hf heq, heq.eq_of_nhds]
  rfl

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1323

noncomputable section WrapFile1324
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder InnerProductSpace

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderEvaluate (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) (v : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.apply ℝ F v) A

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_holderEvaluate (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) (v : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEvaluate A v) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A x v := rfl

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderEvaluate_norm_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖holderEvaluate A v‖ ≤ ‖A‖ := by
  have hb : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    exact (L.le_opNorm v).trans (by nlinarith [norm_nonneg L])
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ A).trans (by nlinarith [norm_nonneg A])

section Commutator

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance commutatorFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderFieldCommutator (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i, let b := stdOrthonormalBasis ℝ E i
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate A b)) (holderEvaluate J b) +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderEvaluate H b) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J (holderEvaluate A b)) +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K (holderEvaluate A b)) b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_holderFieldCommutator (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderFieldCommutator hα D H A J K) x =
      ∑ i, let b := stdOrthonormalBasis ℝ E i
        OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x b) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x b) +
        OAI.Analysis.Normed.Function.Holder.HolderMap.value H x b (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x b)) +
        OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x b) b) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderFieldCommutator hα D H A J K) x = _
  simp [holderFieldCommutator, map_sum, OAI.Analysis.Normed.Function.Holder.HolderMap.value_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderFieldCommutator_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) :
    ‖holderFieldCommutator hα D H A J K‖ ≤
      Module.finrank ℝ E * (8 * ‖H‖ * ‖A‖ * ‖J‖ + 4 * ‖D‖ * ‖A‖ * ‖K‖) := by
  unfold holderFieldCommutator
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
        (8 * ‖H‖ * ‖A‖ * ‖J‖ + 4 * ‖D‖ * ‖A‖ * ‖K‖) := by
      apply Finset.sum_le_sum
      intro i _
      let b := stdOrthonormalBasis ℝ E i
      have hb : ‖b‖ ≤ 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i |>.le
      have h1 : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate A b))
          (holderEvaluate J b)‖ ≤ 4 * ‖H‖ * ‖A‖ * ‖J‖ := by
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * (2 * ‖H‖ * ‖A‖) * ‖J‖ := by
            gcongr
            · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity))
            · exact holderEvaluate_norm_le J hb
          _ = _ := by ring
      have h2 : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderEvaluate H b)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J (holderEvaluate A b))‖ ≤ 4 * ‖H‖ * ‖A‖ * ‖J‖ := by
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * ‖H‖ * (2 * ‖J‖ * ‖A‖) := by
            gcongr
            · exact holderEvaluate_norm_le H hb
            · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity))
          _ = _ := by ring
      have h3 : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D
          (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K (holderEvaluate A b)) b)‖ ≤
          4 * ‖D‖ * ‖A‖ * ‖K‖ := by
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * ‖D‖ * (2 * ‖K‖ * ‖A‖) := by
            gcongr
            exact (holderEvaluate_norm_le _ hb).trans
              ((OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity)))
          _ = _ := by ring
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Commutator
end OAI.Analysis.PDE.Elliptic
end
end WrapFile1324

noncomputable section WrapFile1325
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFieldGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFieldSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFieldSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFieldSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFieldThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdComposeFieldThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderThirdComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T
    (holderEvaluate J q)) (holderEvaluate J v)) (holderEvaluate J w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate (holderEvaluate K q) v))
    (holderEvaluate J w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J v))
    (holderEvaluate (holderEvaluate K q) w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J q))
    (holderEvaluate (holderEvaluate K v) w) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate L q) v) w)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_holderThirdComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α) (q v w : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderThirdComposeComponent hα D H T J K L q v w) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x q) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x q v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x q w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x q) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x v w) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x q v w) := rfl

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderThirdComposeComponent_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {q v w : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖holderThirdComposeComponent hα D H T J K L q v w‖ ≤
      8*‖T‖*‖J‖^3 + 12*‖H‖*‖K‖*‖J‖ + 2*‖D‖*‖L‖ := by
  have hpair (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H a) b‖ ≤ 4*‖H‖*‖a‖*‖b‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2*(2*‖H‖*‖a‖)*‖b‖ := by
        gcongr
        exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα H a
      _ = _ := by ring
  have htriple (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T a) b) c‖ ≤
        8*‖T‖*‖a‖*‖b‖*‖c‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2*(2*(2*‖T‖*‖a‖)*‖b‖)*‖c‖ := by
        gcongr
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        gcongr
        exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα T a
      _ = _ := by ring
  have hKn (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate K a) b‖ ≤ ‖K‖ :=
    (holderEvaluate_norm_le _ hb).trans (holderEvaluate_norm_le _ ha)
  let a := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T
    (holderEvaluate J q)) (holderEvaluate J v)) (holderEvaluate J w)
  let b := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate (holderEvaluate K q) v))
    (holderEvaluate J w)
  let c := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J v))
    (holderEvaluate (holderEvaluate K q) w)
  let d := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate J q))
    (holderEvaluate (holderEvaluate K v) w)
  let e := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate L q) v) w)
  have ha : ‖a‖ ≤ 8*‖T‖*‖J‖^3 := by
    apply (htriple _ _ _).trans
    calc
      _ ≤ 8*‖T‖*‖J‖*‖J‖*‖J‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hq
        · exact holderEvaluate_norm_le _ hv
        · exact holderEvaluate_norm_le _ hw
      _ = _ := by ring
  have hb : ‖b‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    gcongr
    · exact hKn q v hq hv
    · exact holderEvaluate_norm_le _ hw
  have hc : ‖c‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hv
        · exact hKn q w hq hw
      _ = _ := by ring
  have hd : ‖d‖ ≤ 4*‖H‖*‖K‖*‖J‖ := by
    apply (hpair _ _).trans
    calc
      _ ≤ 4*‖H‖*‖J‖*‖K‖ := by
        gcongr
        · exact holderEvaluate_norm_le _ hq
        · exact hKn v w hv hw
      _ = _ := by ring
  have he : ‖e‖ ≤ 2*‖D‖*‖L‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (holderEvaluate_norm_le _ hw).trans
      ((holderEvaluate_norm_le _ hv).trans (holderEvaluate_norm_le _ hq))
  change ‖a+b+c+d+e‖ ≤ _
  linarith [norm_add_le a b, norm_add_le (a+b) c, norm_add_le (a+b+c) d,
    norm_add_le (a+b+c+d) e]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderThirdComposeComponent_value_actual
    {S : Set E} (hα : 0 ≤ α) {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x)
    (q v w : E) (x : S) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderThirdComposeComponent hα D H T J K L q v w) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) x q v w := by
  rw [value_holderThirdComposeComponent, hD, hH, hT, hJ, hK, hL]
  exact (third_fderiv_comp hu.contDiffAt hG.contDiffAt q v w).symm

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1325

noncomputable section WrapFile1808
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance actionsFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderAction₂ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα A a) b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderAction₃ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderAction₂ hα A a b) c

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderAction₄ (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) : OAI.Analysis.Normed.Function.Holder.HolderMap X F α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderAction₃ hα A a b c) d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderAction_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (_ : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα A a‖ ≤ 2*R*N := by
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα A a).trans (by gcongr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderAction₂_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
    ‖holderAction₂ hα A a b‖ ≤ (2*N)^2*R := by
  apply (holderAction_bound hα _ b (by positivity) hN
    (holderAction_bound hα A a hR hN hA ha) hb).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderAction₃_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
    ‖holderAction₃ hα A a b c‖ ≤ (2*N)^3*R := by
  apply (holderAction_bound hα _ c (by positivity) hN
    (holderAction₂_bound hα A a b hR hN hA ha hb) hc).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderAction₄_bound (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
    ‖holderAction₄ hα A a b c d‖ ≤ (2*N)^4*R := by
  apply (holderAction_bound hα _ d (by positivity) hN
    (holderAction₃_bound hα A a b c hR hN hA ha hb hc) hd).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_action_power_mono {N R : ℝ} (hN : 1 ≤ N) (hR : 0 ≤ R)
    {k : ℕ} (hk : k ≤ 4) : (2*N)^k*R ≤ (2*N)^4*R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 2*N) hk) hR

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1808

noncomputable section WrapFile1810
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeScalar4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField1Group : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField1Space : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthComposeField4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderFourthComposeTerms (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (i : Fin 15) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  match i.val with
  | 0 => holderAction₄ hα Q (holderEvaluate (J) q) (holderEvaluate (J) v) (holderEvaluate (J) w) (holderEvaluate (J) z)
  | 1 => holderAction₃ hα T (holderEvaluate (holderEvaluate (K) q) v) (holderEvaluate (J) w) (holderEvaluate (J) z)
  | 2 => holderAction₃ hα T (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (K) q) w) (holderEvaluate (J) z)
  | 3 => holderAction₃ hα T (holderEvaluate (J) v) (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (K) q) z)
  | 4 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (holderEvaluate (K) v) w) (holderEvaluate (J) z)
  | 5 => holderAction₂ hα H (holderEvaluate (holderEvaluate (holderEvaluate (L) q) v) w) (holderEvaluate (J) z)
  | 6 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) v) w) (holderEvaluate (holderEvaluate (K) q) z)
  | 7 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (K) v) z)
  | 8 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) q) w) (holderEvaluate (holderEvaluate (K) v) z)
  | 9 => holderAction₂ hα H (holderEvaluate (J) w) (holderEvaluate (holderEvaluate (holderEvaluate (L) q) v) z)
  | 10 => holderAction₃ hα T (holderEvaluate (J) q) (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (K) w) z)
  | 11 => holderAction₂ hα H (holderEvaluate (holderEvaluate (K) q) v) (holderEvaluate (holderEvaluate (K) w) z)
  | 12 => holderAction₂ hα H (holderEvaluate (J) v) (holderEvaluate (holderEvaluate (holderEvaluate (L) q) w) z)
  | 13 => holderAction₂ hα H (holderEvaluate (J) q) (holderEvaluate (holderEvaluate (holderEvaluate (L) v) w) z)
  | _ => OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D (holderEvaluate (holderEvaluate (holderEvaluate (holderEvaluate (V) q) v) w) z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderFourthComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  ∑ i : Fin 15, holderFourthComposeTerms hα D H T Q J K L V q v w z i

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderFourthComposeTerms_bound (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (i : Fin 15) :
    ‖holderFourthComposeTerms hα D H T Q J K L V q v w z i‖ ≤ (2*N)^4*R := by
  have hN₀ : 0 ≤ N := le_trans zero_le_one hN
  have hj (a : E) (ha : ‖a‖ ≤ 1) : ‖holderEvaluate J a‖ ≤ N :=
    (holderEvaluate_norm_le J ha).trans hJ
  have hk (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate K a) b‖ ≤ N :=
    (holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le K ha).trans hK)
  have hl (a b c : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate (holderEvaluate L a) b) c‖ ≤ N :=
    (holderEvaluate_norm_le _ hc).trans
      ((holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le L ha).trans hL))
  have hvv (a b c d : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate (holderEvaluate (holderEvaluate V a) b) c) d‖ ≤ N :=
    (holderEvaluate_norm_le _ hd).trans ((holderEvaluate_norm_le _ hc).trans
      ((holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le V ha).trans hV)))
  have h1 (a : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D a‖ ≤ (2*N)^4*R := by
    calc
      _ ≤ 2*R*N := holderAction_bound hα D a hR hN₀ hD ha
      _ = (2*N)^1*R := by ring
      _ ≤ _ := holder_action_power_mono hN hR (by norm_num)
  have h2 (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
      ‖holderAction₂ hα H a b‖ ≤ (2*N)^4*R :=
    (holderAction₂_bound hα H a b hR hN₀ hH ha hb).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h3 (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
      ‖holderAction₃ hα T a b c‖ ≤ (2*N)^4*R :=
    (holderAction₃_bound hα T a b c hR hN₀ hT ha hb hc).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h4 (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
      ‖holderAction₄ hα Q a b c d‖ ≤ (2*N)^4*R :=
    holderAction₄_bound hα Q a b c d hR hN₀ hQ ha hb hc hd
  fin_cases i
  · exact h4 _ _ _ _ (hj q hq) (hj v hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hk q v hq hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hk q w hq hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hj w hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hk v w hv hw) (hj z hz)
  · exact h2 _ _ (hl q v w hq hv hw) (hj z hz)
  · exact h2 _ _ (hk v w hv hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hj w hw) (hk v z hv hz)
  · exact h2 _ _ (hk q w hq hw) (hk v z hv hz)
  · exact h2 _ _ (hj w hw) (hl q v z hq hv hz)
  · exact h3 _ _ _ (hj q hq) (hj v hv) (hk w z hw hz)
  · exact h2 _ _ (hk q v hq hv) (hk w z hw hz)
  · exact h2 _ _ (hj v hv) (hl q w z hq hw hz)
  · exact h2 _ _ (hj q hq) (hl v w z hv hw hz)
  · exact h1 _ (hvv q v w z hq hv hw hz)

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderFourthComposeComponent_bound (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖holderFourthComposeComponent hα D H T Q J K L V q v w z‖ ≤ 15*((2*N)^4*R) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 15, (2*N)^4*R := Finset.sum_le_sum (fun i _ =>
      holderFourthComposeTerms_bound hα D H T Q J K L V hR hN hD hH hT hQ hJ hK hL hV hq hv hw hz i)
    _ = _ := by simp

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_holderFourthComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderFourthComposeComponent hα D H T Q J K L V q v w z) x =
      fourthChainValue (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value H x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value T x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) q v w z := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderFourthComposeComponent hα D H T Q J K L V q v w z) x = _
  simp [holderFourthComposeComponent, holderFourthComposeTerms, Fin.sum_univ_succ,
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_add, holderAction₂, holderAction₃, holderAction₄, fourthChainValue, add_assoc]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1810

noncomputable section WrapFile1355
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_jet_hasFDerivWithinAt {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure S)) (hD : ContinuousOn D (closure S))
    (hd : ∀ y ∈ S, HasFDerivAt f (D y) y) {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt f (D x) (closure S) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hS
    (fun y hy => (hf y hy).mono subset_closure)
  apply ((hD x hx).mono subset_closure).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy).fderiv.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_jet_boundary_trace {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure S)) (hD : ContinuousOn D (closure S))
    (hd : ∀ y ∈ S, HasFDerivAt f (D y) y) {x v : E} (hx : x ∈ closure S)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ closure S)
    (hzero : ∀ᶠ t : ℝ in 𝓝 0, f (x + t • v) = f x) : D x v = 0 := by
  have hj := continuous_jet_hasFDerivWithinAt hS hconv hf hD hd hx
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hh : HasDerivAt (fun t : ℝ => f (x + t • v)) (D x v) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using
      hj.comp_hasDerivAt_of_eq 0 hl hline (by simp)
  exact hh.unique ((hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq hzero)

end OAI.Analysis.PDE.Elliptic
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivWithinAt_chart_value (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y))
      ((OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) (G x)).comp (fderiv ℝ G x))
      (closure S) x := by
  apply OAI.Analysis.PDE.Elliptic.continuous_jet_hasFDerivWithinAt hS hconv
    ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)).comp hG.continuous.continuousOn hGK)
    (D := fun y => (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) (G y)).comp (fderiv ℝ G y))
  · exact ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U)).comp
      hG.continuous.continuousOn hGK).clm_comp (hG.continuous_fderiv one_ne_zero).continuousOn
  · intro y hy
    exact (U.hasFDerivAt_value_extension (hGΩ hy)).comp y
      (hG.differentiable one_ne_zero y).hasFDerivAt
  · exact hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_tangential_trace_zero (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x v : E} (hx : x ∈ closure S)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ closure S)
    (hzero : ∀ᶠ t : ℝ in 𝓝 0,
      OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G (x + t • v)) = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G x)) :
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) (G x) (fderiv ℝ G x v) = 0 := by
  have hj := U.hasFDerivWithinAt_chart_value hS hconv hG hGK hGΩ hx
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hh : HasDerivAt
      (fun t : ℝ => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G (x + t • v)))
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) (G x) (fderiv ℝ G x v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.comp_apply] using
      hj.comp_hasDerivAt_of_eq 0 hl hline (by simp)
  exact hh.unique ((hasDerivAt_const (0 : ℝ)
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G x))).congr_of_eventuallyEq hzero)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_tangential_trace_eq (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x v : E} (hx : x ∈ closure S) {B : E → F} (hB : DifferentiableAt ℝ B (G x))
    (hline : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ closure S)
    (htrace : ∀ᶠ t : ℝ in 𝓝 0,
      OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G (x + t • v)) = B (G (x + t • v))) :
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) (G x) (fderiv ℝ G x v) =
      fderiv ℝ B (G x) (fderiv ℝ G x v) := by
  have hj := U.hasFDerivWithinAt_chart_value hS hconv hG hGK hGΩ hx
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hh : HasDerivAt
      (fun t : ℝ => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G (x + t • v)))
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U) (G x) (fderiv ℝ G x v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.comp_apply] using
      hj.comp_hasDerivAt_of_eq 0 hl hline (by simp)
  have hg : HasDerivAt (fun t : ℝ => B (G (x + t • v)))
      (fderiv ℝ B (G x) (fderiv ℝ G x v)) 0 := by
    have hc := hB.hasFDerivAt.comp x (hG.differentiable one_ne_zero x).hasFDerivAt
    simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.comp_apply] using
      hc.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact hh.unique (hg.congr_of_eventuallyEq htrace)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1355

noncomputable section WrapFile1356
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance chartJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_secondDerivative_le (U : C2Holder (F := F) hΩK α) :
    ‖C2Holder.secondDerivative U‖ ≤ ‖U‖ :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.value_norm_le _).trans ((le_max_right _ _).trans (le_max_right _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivWithinAt_chart_first (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt (fun y => boundedZeroExtension (C2Holder.firstDerivative U) (G y))
      ((boundedZeroExtension (C2Holder.secondDerivative U) (G x)).comp (fderiv ℝ G x))
      (closure S) x := by
  apply OAI.Analysis.PDE.Elliptic.continuous_jet_hasFDerivWithinAt hS hconv
    ((continuousOn_boundedZeroExtension (C2Holder.firstDerivative U)).comp
      hG.continuous.continuousOn hGK)
    (D := fun y => (boundedZeroExtension (C2Holder.secondDerivative U) (G y)).comp (fderiv ℝ G y))
  · exact ((continuousOn_boundedZeroExtension (C2Holder.secondDerivative U)).comp
      hG.continuous.continuousOn hGK).clm_comp (hG.continuous_fderiv one_ne_zero).continuousOn
  · intro y hy
    exact (U.hasFDerivAt_first_extension (hGΩ hy)).comp y
      (hG.differentiable one_ne_zero y).hasFDerivAt
  · exact hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_first_lipschitz (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (_ : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    {x y : E} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    ‖C2Holder.firstDerivative U ⟨G x, hGK hx⟩ - C2Holder.firstDerivative U ⟨G y, hGK hy⟩‖ ≤
      L * ‖U‖ * ‖x-y‖ := by
  have hb : ∀ z ∈ closure S,
      ‖(boundedZeroExtension (C2Holder.secondDerivative U) (G z)).comp (fderiv ℝ G z)‖ ≤ L * ‖U‖ := by
    intro z hz
    rw [boundedZeroExtension_apply _ (hGK hz)]
    calc
      _ ≤ ‖C2Holder.secondDerivative U ⟨G z, hGK hz⟩‖ * ‖fderiv ℝ G z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖ * L := mul_le_mul
        (((C2Holder.secondDerivative U).norm_coe_le_norm _).trans U.norm_secondDerivative_le)
        (hDG z hz) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hh := hconv.closure.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => U.hasFDerivWithinAt_chart_first hS hconv hG hGK hGΩ hz) hb hy hx
  simpa only [boundedZeroExtension_apply _ (hGK hx),
    boundedZeroExtension_apply _ (hGK hy)] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_first_holder (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1) :
    ∃ D : HolderMap (closure S) (E →L[ℝ] F) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = C2Holder.firstDerivative U ⟨G x, hGK x.property⟩) ∧
      ‖D‖ ≤ max 1 L * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => C2Holder.firstDerivative U ⟨G x, hGK x.property⟩)
      ((C2Holder.firstDerivative U).continuous.comp
        ((hG.continuous.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((C2Holder.firstDerivative U).norm_coe_le_norm _).trans U.norm_firstDerivative_le)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L*‖U‖)*(dist x y)^α := by
    intro x y
    have hd : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam _ x.property _ y.property) hα1
    exact (U.chart_first_lipschitz hS hconv hG hGK hGΩ hL hDG x.property y.property).trans
      (by simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_left hd (show 0 ≤ L*‖U‖ by positivity))
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_second_holder (U : C2Holder (F := F) hΩK α)
    {G : E → E} (hG : Continuous G) (hGK : MapsTo G (closure S) K)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖)
    (hα : 0 ≤ α) :
    ∃ H : HolderMap (closure S) (E →L[ℝ] E →L[ℝ] F) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = C2Holder.secondDerivative U ⟨G x, hGK x.property⟩) ∧
      ‖H‖ ≤ max 1 (L^α) * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => C2Holder.secondDerivative U ⟨G x, hGK x.property⟩)
      ((C2Holder.secondDerivative U).continuous.comp
        ((hG.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((C2Holder.secondDerivative U).norm_coe_le_norm _).trans U.norm_secondDerivative_le)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L^α*‖U‖)*(dist x y)^α := by
    intro x y
    have hh := U.secondDerivative_holder ⟨G x, hGK x.property⟩ ⟨G y, hGK y.property⟩
    calc
      _ ≤ ‖U‖ * ‖G x-G y‖^α := by
        change ‖C2Holder.secondDerivative U _ - C2Holder.secondDerivative U _‖ ≤ _
        simpa only [Subtype.dist_eq, dist_eq_norm] using hh
      _ ≤ ‖U‖ * (L*‖(x:E)-(y:E)‖)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hLip _ x.property _ y.property) hα) (norm_nonneg _)
      _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _), Subtype.dist_eq, dist_eq_norm]; ring
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1356

noncomputable section WrapFile1418
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trace_comp_eq_coordinate_contraction
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A G : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ E (A.comp G).toLinearMap =
      ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * inner ℝ (G (b i)) (b j) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (G (b i))) = _
  have hs : inner ℝ (A (b i)) (G (b i)) = inner ℝ (b i) (A (G (b i))) :=
    hA (b i) (G (b i))
  rw [← hs]
  have hh := b.sum_inner_mul_inner (A (b i)) (G (b i))
  simpa only [real_inner_comm (b _) (G (b i))] using hh.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_eq_indexedNondivergenceOperator {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hu : ContDiff ℝ 2 u) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : (A x).toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator
      (fun y => OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix (A y)) u x := by
  rw [OAI.Analysis.PDE.Elliptic.ellipticTrace, trace_comp_eq_coordinate_contraction (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  change inner ℝ (A x (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (OAI.Analysis.PDE.Dirichlet.coordinateVector j) *
    inner ℝ (fderiv ℝ (gradient u) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hu]
  rfl

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1418
