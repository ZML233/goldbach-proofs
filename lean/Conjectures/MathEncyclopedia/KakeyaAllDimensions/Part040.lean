import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part027
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part030
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part031
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part032

noncomputable section WrapFile0111
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_dyadicAnnularConvolution {n : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hf : Integrable f) (k : ℤ) :
    Continuous (dyadicAnnularConvolution χ k f) := by
  rw [dyadicAnnularConvolution_eq_fourierInv hχ hc hf k]
  have hm : Continuous (fun ξ : Space n ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))) := by
    fun_prop
  have hcm : HasCompactSupport (fun ξ : Space n ↦ χ ((2 : ℝ) ^ (-k) • ((2 * Real.pi) • ξ))) :=
    (hc.comp_smul (ne_of_gt (zpow_pos (by norm_num) (-k)))).comp_smul (by positivity)
  exact continuous_fourierInv_of_integrable
    ((hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hcm.mul_right)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_dyadicAnnularConvolution_vector_two {n N : ℕ} {χ f : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hband : ∀ ξ, χ ξ ≠ 0 →
      (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (N : ℤ))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ ξ, ‖χ ξ‖ ≤ M)
    (hf : Integrable f) (hf2 : MemLp f 2) (s : Finset ℤ) :
    eLpNorm (fun x ↦ OAI.Analysis.Fourier.SquareFunction.vectorNorm (fun i : s ↦ dyadicAnnularConvolution χ i.val f x)) 2 volume ≤
      ENNReal.ofReal ((2 * (N : ℝ) + 1) * M ^ 2) ^ (1 / 2 : ℝ) * eLpNorm f 2 volume := by
  have H := dyadicAnnularConvolution_L2 hχ hc hband hM hbound hf hf2
  have hv (i : s) : Measurable (dyadicAnnularConvolution χ i.val f) :=
    (continuous_dyadicAnnularConvolution hχ hc hf i.val).measurable
  have hn := eLpNorm_vectorNorm_two_eq_energy (μ := (volume : Measure (Space n)))
    (fun i : s ↦ dyadicAnnularConvolution χ i.val f) hv (fun i ↦ H.1 i.val)
  rw [hn, eLpNorm_two_eq_energy hf2]
  have he : (∫ x, ∑ i : s, ‖dyadicAnnularConvolution χ i.val f x‖ ^ 2) =
      ∫ x, ∑ k ∈ s, ‖dyadicAnnularConvolution χ k f x‖ ^ 2 := by
    congr 1
    funext x
    exact Finset.sum_coe_sort s (fun k : ℤ ↦ ‖dyadicAnnularConvolution χ k f x‖ ^ 2)
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (((2 * (N : ℝ) + 1) * M ^ 2) * ∫ x, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (H.2 s)) (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0111

noncomputable section WrapFile0204
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dilatedShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedShellCycles_eq_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    (Λ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dilatedShellCycles φ Λ ρ f x = OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / ρ) f x (Λ / ρ) := by
  unfold dilatedShellCycles OAI.Analysis.Fourier.SquareFunction.thinShellCycles
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  have h : (Λ / ρ - ‖ξ‖) / (1 / ρ) = Λ - ρ * ‖ξ‖ := by field_simp
  rw [h]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dyadicShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) : ℝ≥0∞ :=
  ⨆ ρ : Icc (1 : ℝ) 2, ‖dilatedShellCycles φ Λ ρ.val f x‖ₑ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_dyadicShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Measurable (dyadicShellMax φ Λ f) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro ρ
  have hρ : ρ.val ≠ 0 := by linarith [ρ.property.1]
  have he : dilatedShellCycles φ Λ ρ.val f =
      fun x ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ (1 / ρ.val) f x (Λ / ρ.val) :=
    funext (dilatedShellCycles_eq_thinShellCycles φ Λ hρ f)
  rw [he]
  exact (continuous_thinShellCycles_space φ (1 / ρ.val) f (Λ / ρ.val)).enorm.lowerSemicontinuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicShellMax_le_localThinShellMax {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    dyadicShellMax φ Λ f x ≤ localThinShellMax φ f x := by
  apply iSup_le
  intro ρ
  have hρ : 0 < ρ.val := by linarith [ρ.property.1]
  have hi : 1 / ρ.val ∈ Icc (1 / 2 : ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ hρ).mpr
      linarith [ρ.property.2]
    · apply (div_le_iff₀ hρ).mpr
      linarith [ρ.property.1]
  rw [dilatedShellCycles_eq_thinShellCycles φ Λ hρ.ne']
  exact le_iSup_of_le (Λ / ρ.val) (le_iSup_of_le ⟨1 / ρ.val, hi⟩ le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilatedShellCycles_annularProject {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ) (f : SchwartzMap (Space n) ℂ)
    (hcut : ∀ ξ : Space n, φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1)
    (x : Space n) :
    dilatedShellCycles φ Λ ρ (annularProject χ h f) x = dilatedShellCycles φ Λ ρ f x := by
  unfold dilatedShellCycles
  apply Real.fourierInv_congr_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [fourier_annularProject hχ hc hh f]
    by_cases hz : φ (Λ - ρ * ‖ξ‖) = 0
    · simp only [hz, zero_mul]
    · rw [hcut ξ hz, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_dyadicShellMax (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzero : (0 : Space n) ∉ tsupport ψ) (hcover : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Λ : ℝ,
      (∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
        φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (h • ((2 * Real.pi) • ξ)) = 1) →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, hmax⟩ := localSmoothing_localThinShellMax hls hn hψ hcψ hzero φ hp hε
  obtain ⟨B, hB, hproj⟩ := annularProject_uniform_bound hχ hcχ
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro h hh hhone Λ hcut f
  have he : dyadicShellMax φ Λ (annularProject χ h f) = dyadicShellMax φ Λ f := by
    funext x
    unfold dyadicShellMax
    apply iSup_congr
    intro ρ
    rw [dilatedShellCycles_annularProject hχ hcχ hh φ Λ ρ.val f (hcut ρ.val ρ.property)]
  have hupper := eLpNorm_mono_enorm (measurable_dyadicShellMax φ Λ (annularProject χ h f)).aestronglyMeasurable
    (p := ENNReal.ofReal p) (μ := volume) (g := localThinShellMax φ (annularProject χ h f))
    (fun x ↦ by simpa only [enorm_eq_self] using dyadicShellMax_le_localThinShellMax φ Λ (annularProject χ h f) x)
  rw [he] at hupper
  have HM := (hmax h hh hhone (annularProject χ h f)
    (annularProject_support_cutoff hχ hcχ hh f hcover)).2
  have hp1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have HQ := hproj h hh f (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top
  have H : eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (A * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
    calc
      _ ≤ ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
          (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) volume) :=
        hupper.trans (HM.trans (mul_le_mul' le_rfl HQ))
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
  exact ⟨H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top), H⟩

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0204

noncomputable section WrapFile0205
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_dyadicShellMax_of_support (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (R : ℝ)
    (hR : ∀ t, φ t ≠ 0 → |t| ≤ R) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ → 2 * R ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨χ, hχ, hcχ, hzeroχ, honeχ, hbandχ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 4) (b := Real.pi / 2) (c := 4 * Real.pi) (d := 8 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  obtain ⟨ψ, hψ, hcψ, hzeroψ, honeψ, hbandψ⟩ := exists_annular_cutoff (n := n)
    (a := Real.pi / 8) (b := Real.pi / 4) (c := 8 * Real.pi) (d := 16 * Real.pi)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcover : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1 := by
    intro ξ hξ
    exact honeψ ξ (hbandχ ξ hξ).1.le (hbandχ ξ hξ).2.le
  obtain ⟨C, hC, hmax⟩ := localSmoothing_dyadicShellMax hls hn hχ hcχ hψ hcψ hzeroψ hcover φ hp hε
  refine ⟨C, hC, ?_⟩
  intro Λ hΛ hΛR f
  have hΛ0 : 0 < Λ := by linarith
  have hh : Λ⁻¹ ≤ 1 := (inv_le_one₀ hΛ0).mpr hΛ
  have hcut : ∀ ρ ∈ Icc (1 : ℝ) 2, ∀ ξ : Space n,
      φ (Λ - ρ * ‖ξ‖) ≠ 0 → χ (Λ⁻¹ • ((2 * Real.pi) • ξ)) = 1 := by
    intro ρ hρ ξ hξ
    have hphase := abs_le.mp (hR (Λ - ρ * ‖ξ‖) hξ)
    have hlo : Λ / 4 ≤ ‖ξ‖ := by nlinarith [hρ.2, norm_nonneg ξ]
    have hhi : ‖ξ‖ ≤ 2 * Λ := by nlinarith [hρ.1, norm_nonneg ξ]
    have he : ‖Λ⁻¹ • ((2 * Real.pi) • ξ)‖ = (2 * Real.pi * ‖ξ‖) / Λ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hΛ0), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      ring
    apply honeχ
    · rw [he]
      apply (le_div_iff₀ hΛ0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * Real.pi)]
    · rw [he]
      apply (div_le_iff₀ hΛ0).mpr
      nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2 * Real.pi)]
  have H := hmax Λ⁻¹ (inv_pos.mpr hΛ0) hh Λ hcut f
  simpa only [Real.inv_rpow hΛ0.le, Real.rpow_neg hΛ0.le, inv_inv] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_dyadicShellMax_compact (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) (φ : SchwartzMap ℝ ℂ) (hc : HasCompactSupport (φ : ℝ → ℂ))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℝ, 1 ≤ L ∧ ∀ Λ : ℝ, L ≤ Λ → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ∧
      eLpNorm (dyadicShellMax φ Λ f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * Λ ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  have hr : ∀ t, φ t ≠ 0 → |t| ≤ R := by
    intro t ht
    have h := hR (subset_closure ht)
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using h
  obtain ⟨C, hC, hmax⟩ := localSmoothing_dyadicShellMax_of_support hls hn φ R hr hp hε
  refine ⟨C, hC, max 1 (2 * R), le_max_left _ _, ?_⟩
  intro Λ hΛ f
  exact hmax Λ ((le_max_left _ _).trans hΛ) ((le_max_right _ _).trans hΛ) f

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0205

noncomputable section WrapFile0058
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_projected_thinShell_mixed (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ ψ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hzero : (0 : Space n) ∉ tsupport ψ)
    (hcut : ∀ ξ, χ ξ ≠ 0 → ψ ξ = 1)
    (φ : SchwartzMap ℝ ℂ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (thinShellSquareNorm φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f))
        (ENNReal.ofReal p) volume ∧
      eLpNorm (thinShellSquareNorm φ δ (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f))
        (ENNReal.ofReal p) volume ≤
        (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbase⟩ := localSmoothing_thinShell_mixed hls hn hψ hcψ hzero φ hp hε
  obtain ⟨A, hA, hproj⟩ := OAI.Analysis.Fourier.BochnerRiesz.annularProject_uniform_bound hχ hcχ
  refine ⟨C * ENNReal.ofReal A, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, ?_⟩
  intro δ hδ hδone f
  have hs : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) ξ ≠ 0 → ψ ξ = 1 := by
    simpa only [one_smul] using OAI.Analysis.Fourier.BochnerRiesz.annularProject_support_cutoff hχ hcχ
      (by norm_num : (0 : ℝ) < 1) f hcut
  have hb := hbase δ hδ hδone (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ 1 f) hs
  refine ⟨hb.1, hb.2.trans ?_⟩
  have hpone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnorm := hproj 1 (by norm_num) f (ENNReal.ofReal p) hpone ENNReal.ofReal_ne_top
  calc
    _ ≤ (C * ENNReal.ofReal (δ ^ (1 / 2 - (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)))) *
        (ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) volume) := mul_le_mul_right hnorm _
    _ = _ := by ac_rfl

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0058

noncomputable section WrapFile0060
namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev RadiusInterval := Icc (1 : ℝ) 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def radiusMeasure : Measure RadiusInterval :=
  (volume : Measure ℝ).comap Subtype.val

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusMeasure_univ : radiusMeasure univ = 1 := by
  let := Measure.Subtype.measureSpace (p := fun r : ℝ => r ∈ Icc (1 : ℝ) 2)
  change (volume : Measure RadiusInterval) univ = 1
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance radiusMeasure_isFinite : IsFiniteMeasure radiusMeasure where
  measure_univ_lt_top := by rw [radiusMeasure_univ]; exact ENNReal.one_lt_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable abbrev RadiusHilbert := Lp ℂ 2 radiusMeasure

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def radiusToL2 : C(RadiusInterval, ℂ) →L[ℂ] RadiusHilbert :=
  ContinuousMap.toLp 2 radiusMeasure ℂ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusToL2_coe (f : C(RadiusInterval, ℂ)) :
    (radiusToL2 f : RadiusInterval → ℂ) =ᵐ[radiusMeasure] f :=
  ContinuousMap.coeFn_toLp radiusMeasure f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_radiusToL2 (f : C(RadiusInterval, ℂ)) :
    ‖radiusToL2 f‖ₑ = eLpNorm f 2 radiusMeasure := by
  rw [Lp.enorm_def, eLpNorm_congr_ae (radiusToL2_coe f)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusToL2_norm_le : ‖radiusToL2‖ ≤ 1 := by
  have hm : measureUnivNNReal radiusMeasure = 1 := by
    apply ENNReal.coe_injective
    rw [coe_measureUnivNNReal, radiusMeasure_univ]
    rfl
  have h := ContinuousMap.toLp_norm_le (p := (2 : ℝ≥0∞)) (E := ℂ) radiusMeasure (𝕜 := ℂ)
  simpa only [radiusToL2, hm, NNReal.coe_one, Real.one_rpow] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_radiusToL2_le (f : C(RadiusInterval, ℂ)) : ‖radiusToL2 f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖radiusToL2‖ * ‖f‖ := radiusToL2.le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right radiusToL2_norm_le (norm_nonneg _)
    _ = _ := one_mul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_radius_restriction (f : ℝ → ℂ) (p : ℝ≥0∞) :
    eLpNorm (fun r : RadiusInterval => f r) p radiusMeasure =
      eLpNorm f p (volume.restrict (Icc (1 : ℝ) 2)) := by
  have h := (MeasurableEmbedding.subtype_coe measurableSet_Icc).eLpNorm_map_measure
    (g := f) (p := p) (μ := radiusMeasure)
  rw [radiusMeasure, map_comap_subtype_coe measurableSet_Icc] at h
  exact h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_radiusToL2_le_global (f : ℝ → ℂ) (hf : Continuous f) :
    ‖radiusToL2 ⟨fun r : RadiusInterval => f r, hf.comp continuous_subtype_val⟩‖ₑ ≤
      eLpNorm f 2 volume := by
  rw [enorm_radiusToL2]
  change eLpNorm (fun r : RadiusInterval => f r) 2 radiusMeasure ≤ _
  rw [eLpNorm_radius_restriction]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0060

noncomputable section WrapFile0082
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : Space n)
    {a : Space n → E} (ha : Integrable a) :
    Integrable (fun ξ => spatialPhase x ξ • a ξ) := by
  have hmeas : AEStronglyMeasurable (fun ξ => spatialPhase x ξ • a ξ) volume :=
    (continuous_spatialPhase x).aestronglyMeasurable.smul ha.aestronglyMeasurable
  have hn (ξ : Space n) : ‖spatialPhase x ξ • a ξ‖ ≤ ‖a ξ‖ := by
    rw [norm_smul, norm_spatialPhase, one_mul]
  exact ha.mono hmeas (Filter.Eventually.of_forall hn)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_eq_spatialPhase_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (a : Space n → E) (x : Space n) :
    𝓕⁻ a x = ∫ ξ, spatialPhase x ξ • a ξ := by
  rw [Real.fourierInv_eq']
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_continuousMap_apply {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} (hm : Integrable m)
    (x : Space n) (r : RadiusInterval) :
    (𝓕⁻ m x) r = 𝓕⁻ (fun ξ => m ξ r) x := by
  rw [fourierInv_eq_spatialPhase_smul, fourierInv_eq_spatialPhase_smul,
    ContinuousMap.integral_apply (integrable_spatialPhase_smul x hm)]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def radiusFourierKernel {n : ℕ} (m : Space n → C(RadiusInterval, ℂ))
    (x : Space n) : RadiusHilbert := radiusToL2 (𝓕⁻ m x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusFourierKernel_coe {n : ℕ} {m : Space n → C(RadiusInterval, ℂ)}
    (hm : Integrable m) (x : Space n) :
    (radiusFourierKernel m x : RadiusInterval → ℂ) =ᵐ[radiusMeasure]
      (fun r => 𝓕⁻ (fun ξ => m ξ r) x) := by
  filter_upwards [radiusToL2_coe (𝓕⁻ m x)] with r hr
  exact hr.trans (fourierInv_continuousMap_apply hm x r)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiable_fourierInv_compact {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : Space n → E} (hm : Continuous m) (hc : HasCompactSupport m) :
    Differentiable ℝ (𝓕⁻ m) := by
  have hi : Integrable m := hm.integrable_of_hasCompactSupport hc
  have hw : Integrable (fun ξ => ‖ξ‖ * ‖m ξ‖) :=
    (continuous_norm.mul hm.norm).integrable_of_hasCompactSupport hc.norm.mul_left
  have hn : Differentiable ℝ (fun x : Space n => -x) := differentiable_id.neg
  have h := (Real.differentiable_fourier hi hw).comp hn
  have he : 𝓕⁻ m = fun x => 𝓕 m (-x) := funext (Real.fourierInv_eq_fourier_neg m)
  rw [he]
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiable_radiusFourierKernel {n : ℕ}
    {m : Space n → C(RadiusInterval, ℂ)} (hm : Continuous m) (hc : HasCompactSupport m) :
    Differentiable ℝ (radiusFourierKernel m) :=
  (radiusToL2.restrictScalars ℝ).differentiable.comp (differentiable_fourierInv_compact hm hc)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_radiusFourierKernel_le {n : ℕ} {m : Space n → C(RadiusInterval, ℂ)}
    (hm : Integrable m) (x : Space n) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ r : RadiusInterval, ‖𝓕⁻ (fun ξ => m ξ r) x‖ ≤ B) :
    ‖radiusFourierKernel m x‖ ≤ B := by
  apply (norm_radiusToL2_le _).trans
  apply (ContinuousMap.norm_le _ hB).2
  intro r
  rw [fourierInv_continuousMap_apply hm x r]
  exact hbound r

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0082

noncomputable section WrapFile0083
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open MeasureTheory FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialPhase_sub {n : ℕ} (x y ξ : Space n) :
    spatialPhase x ξ * spatialPhase (-y) ξ = spatialPhase (x - y) ξ := by
  unfold spatialPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_neg_right, inner_sub_right]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_eq_negative_spatialPhase {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    𝓕 f ξ = ∫ y, spatialPhase (-y) ξ * f y := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp only [spatialPhase, inner_neg_right, smul_eq_mul]
    congr 2
    push_cast
    rw [real_inner_comm ξ y]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFourier_smul_eq_convolve {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {m : Space n → E} {f : Space n → ℂ} (hm : Integrable m) (hf : Integrable f)
    (x : Space n) :
    Integrable (fun y => f y • 𝓕⁻ m (x - y)) ∧
      𝓕⁻ (fun ξ => 𝓕 f ξ • m ξ) x = convolveKernel (𝓕⁻ m) f x := by
  let G : Space n × Space n → E := fun z =>
    spatialPhase (x - z.2) z.1 • (f z.2 • m z.1)
  have hphase : Continuous (fun z : Space n × Space n => spatialPhase (x - z.2) z.1) := by
    unfold spatialPhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hm.norm.mul_prod hf.norm).mono
      (hphase.aestronglyMeasurable.smul
        (hf.aestronglyMeasurable.comp_snd.smul hm.aestronglyMeasurable.comp_fst))
    exact Filter.Eventually.of_forall fun z => by
      change ‖spatialPhase (x - z.2) z.1 • (f z.2 • m z.1)‖ ≤ ‖‖m z.1‖ * ‖f z.2‖‖
      simp only [norm_smul, norm_spatialPhase, Real.norm_eq_abs,
        abs_mul, abs_norm, mul_comm, mul_one, le_refl]
  have hinner (y : Space n) : (∫ ξ, G (ξ, y)) = f y • 𝓕⁻ m (x - y) := by
    rw [fourierInv_eq_spatialPhase_smul]
    simp_rw [G, smul_comm (spatialPhase (x - y) _) (f y)]
    exact integral_smul _ _
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · rw [fourierInv_eq_spatialPhase_smul]
    trans ∫ ξ, ∫ y, G (ξ, y)
    · apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        dsimp only
        rw [fourier_eq_negative_spatialPhase, ← integral_smul_const, ← integral_smul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          dsimp only [G]
          rw [mul_smul, ← smul_assoc, smul_eq_mul, spatialPhase_sub]
    · rw [integral_integral_swap hG]
      exact integral_congr_ae (Filter.Eventually.of_forall hinner)

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0083

noncomputable section WrapFile0211
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ContDiff ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_mul_smooth_eq_convolution {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b) :
    𝓕⁻ (fun ξ ↦ a ξ * b ξ) = OAI.Analysis.Fourier.WavePackets.complexConvolution (𝓕⁻ a) (𝓕⁻ b) volume := by
  let aS : SchwartzMap (Space n) ℂ := hc.toSchwartzMap ha
  let k : SchwartzMap (Space n) ℂ := 𝓕⁻ aS
  have hk : (k : Space n → ℂ) = 𝓕⁻ a := SchwartzMap.fourierInv_coe aS
  have hFk : 𝓕 (k : Space n → ℂ) = a := by
    change (⇑(𝓕 k : SchwartzMap (Space n) ℂ)) = a
    rw [show 𝓕 k = aS from fourier_fourierInv_eq aS]
    rfl
  funext x
  have H := (OAI.Analysis.Fourier.SquareFunction.inverseFourier_smul_eq_convolve hb k.integrable x).2
  rw [hFk] at H
  simpa only [OAI.Analysis.Fourier.SquareFunction.convolveKernel, OAI.Analysis.Fourier.WavePackets.complexConvolution, smul_eq_mul, hk] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_mul_smooth_le {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a ξ * b ξ)) p volume ≤
      eLpNorm (𝓕⁻ a) 1 volume * eLpNorm (𝓕⁻ b) p volume := by
  rw [fourierInv_mul_smooth_eq_convolution ha hc hb]
  exact OAI.Analysis.Fourier.WavePackets.eLpNorm_complexConvolution_le
    (continuous_fourierInv_of_integrable (ha.continuous.integrable_of_hasCompactSupport hc)).aestronglyMeasurable
    (continuous_fourierInv_of_integrable hb).aestronglyMeasurable hp hpt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_dilated_smooth_factor_le {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) {h : ℝ} (hh : 0 < h)
    (hb : Integrable b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a (h • ((2 * Real.pi) • ξ)) * b ξ)) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume * eLpNorm (𝓕⁻ b) p volume := by
  have ham : ContDiff ℝ ∞ (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ))) := by fun_prop
  have hcm : HasCompactSupport (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ))) :=
    (hc.comp_smul hh.ne').comp_smul (by positivity)
  have H := eLpNorm_fourierInv_mul_smooth_le ham hcm hb hp hpt
  have he : (𝓕⁻ (fun ξ : Space n ↦ a (h • ((2 * Real.pi) • ξ)))) =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (h • ξ)) := by
    funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  rw [he, eLpNorm_angularInverse_dilate_one (ha.continuous.integrable_of_hasCompactSupport hc) hh] at H
  exact H

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0211

noncomputable section WrapFile1750
noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedDualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedEndGroup : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedEndSpace : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMapSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMapSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transformedHessianField (hα : 0 ≤ α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.compL ℝ E E ℝ).flip J)
    (OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) B J) +
  OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.compL ℝ E E ℝ) p) T

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_transformedHessianField (hα : 0 ≤ α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) (v w : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα J T p B) x v w =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value B x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x v) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x w) +
        OAI.Analysis.Normed.Function.Holder.HolderMap.value p x (OAI.Analysis.Normed.Function.Holder.HolderMap.value T x v w) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_transformedHessianField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω}
    (hα : 0 ≤ α) {J : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α} {T : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α}
    {p : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α} {B : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α}
    (hJ : ContDiff ℝ q J) (hT : ContDiff ℝ q T)
    (hp : ContDiff ℝ q p) (hB : ContDiff ℝ q B) :
    ContDiff ℝ q (fun y => transformedHessianField hα (J y) (T y) (p y) (B y)) := by
  have hright := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) q).comp (hB.prodMk hJ)
  have hleft := (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ).flip).contDiff.comp hJ
  have hprincipal := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) q).comp (hleft.prodMk hright)
  have hpost := (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ)).contDiff.comp hp
  have hcurvature := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)) q).comp (hpost.prodMk hT)
  exact hprincipal.add hcurvature

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transformedHessianField_identity (hα : 0 ≤ α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    transformedHessianField hα (OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ E))
      (OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) p B = B := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  ext v w
  simp only [value_transformedHessianField,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant,
    ContinuousLinearMap.id_apply,zero_apply,map_zero,add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_transformedHessianField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {J : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α} {T : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α}
    {p : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α} {B : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α}
    (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => transformedHessianField hα (J y) (T y) (p y) (B y)) S := by
  have hright := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) q).comp_contDiffOn (hB.prodMk hJ)
  have hleft := (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ).flip).contDiff.comp_contDiffOn hJ
  have hprincipal := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hleft.prodMk hright)
  have hpost := (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (X := X) (α := α) (ContinuousLinearMap.compL ℝ E E ℝ)).contDiff.comp_contDiffOn hp
  have hcurvature := (OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)) q).comp_contDiffOn (hpost.prodMk hT)
  exact hprincipal.add hcurvature

end OAI.Analysis.PDE.Schauder
end
end WrapFile1750

noncomputable section WrapFile1851
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def levelTangentField (r : E → ℝ) (w e : E) (x : E) : E :=
  e - (fderiv ℝ r x e / fderiv ℝ r x w) • w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem levelTangentField_tangent (r : E → ℝ) (w e x : E)
    (hw : fderiv ℝ r x w ≠ 0) : fderiv ℝ r x (levelTangentField r w e x) = 0 := by
  simp only [levelTangentField, map_sub, map_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ hw, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_levelTangentField {r : E → ℝ} {x : E} (hr : ContDiffAt ℝ 3 r x)
    (w e : E) (hw : fderiv ℝ r x w ≠ 0) : ContDiffAt ℝ 2 (levelTangentField r w e) x := by
  have hd := hr.fderiv_right (m := 2) (by norm_num)
  exact contDiffAt_const.sub (((hd.clm_apply contDiffAt_const).div
    (hd.clm_apply contDiffAt_const) hw).smul contDiffAt_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem levelTangentField_at_base (r : E → ℝ) (w e x : E)
    (he : fderiv ℝ r x e = 0) : levelTangentField r w e x = e := by
  simp [levelTangentField, he]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldDerivative_levelTangentField_zero [CompleteSpace E]
    {r u : E → ℝ} {x : E} (hr : ContDiffAt ℝ 1 r x) (hu : DifferentiableAt ℝ u x)
    (w e : E) (hw : fderiv ℝ r x w ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    fieldDerivative u (levelTangentField r w e) x = 0 := by
  have hne : fderiv ℝ r x ≠ 0 := by
    intro hz
    exact hw (by simp [hz])
  exact OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero (hr.hasStrictFDerivAt_fderiv (by norm_num)) hne
    hu.hasFDerivAt hzero (levelTangentField_tangent r w e x hw)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem flatteningMap_derivative_tangent {r : E → ℝ} {x y : E}
    (hr : DifferentiableAt ℝ r y) (g : E →L[ℝ] ℝ) (w e : E)
    (hgw : g w = 1) (he : g e = 0) (hw : fderiv ℝ r y w ≠ 0) :
    fderiv ℝ (flatteningMap r x g w) y (levelTangentField r w e y) = e := by
  have hd : HasFDerivAt (flatteningMap r x g w)
      (ContinuousLinearMap.id ℝ E + ((fderiv ℝ r y - g).smulRight w)) y := by
    convert ((hasFDerivAt_id y).sub_const x).add
      (((hr.hasFDerivAt.sub_const (r x)).sub
        (g.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))).smul_const w) using 1 <;>
      simp [ContinuousLinearMap.comp_id]
    ext z
    simp [flatteningMap]
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, levelTangentField_tangent r w e y hw]
  simp only [levelTangentField, map_sub, map_smul, he, hgw, smul_eq_mul, mul_one,
    zero_sub, neg_neg, sub_add_cancel]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1851

noncomputable section WrapFile0187
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_schwartz_compact_approx {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      (∀ x, R + 2 ≤ ‖x‖ → g x = 0) ∧
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨u, hu⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hp hpt hfp hε
  let b : ContDiffBump (0 : Space n) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let g : Space n → ℂ := fun x => (b x : ℂ) * u x
  have hgd : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (u.smooth ⊤)
  have hgzero (x : Space n) (hx : R + 2 ≤ ‖x‖) : g x = 0 := by
    have hb : b x = 0 := b.zero_of_le_dist (by simpa only [dist_zero_right] using hx)
    simp only [g, hb, Complex.ofReal_zero, zero_mul]
  have hgc : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) (R + 2))
    intro x hx
    apply hgzero x
    have h := not_le.mp (by simpa only [mem_closedBall, dist_zero_right] using hx)
    exact h.le
  refine ⟨hgc.toSchwartzMap hgd, hgzero, ?_⟩
  apply le_trans _ hu
  apply eLpNorm_mono (hfm.sub hgd.continuous.aestronglyMeasurable)
  intro x
  have he : f x - g x = (b x : ℂ) * (f x - u x) := by
    by_cases hx : ‖x‖ ≤ R
    · have hb : b x = 1 := b.one_of_mem_closedBall (by
        simp only [mem_closedBall, dist_zero_right]
        change ‖x‖ ≤ R + 1
        linarith)
      simp [g, hb]
    · rw [hs x (lt_of_not_ge hx)]
      simp [g]
  change ‖f x - g x‖ ≤ ‖f x - u x‖
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) b.le_one

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_one_le_compact {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {R : ℝ} (hs : Function.support f ⊆ closedBall 0 R) :
    eLpNorm f 1 volume ≤ eLpNorm f p volume *
      volume (closedBall (0 : Space n) R) ^ (1 - 1 / p.toReal) := by
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (closedBall 0 R)) hp hf.restrict
  simpa only [eLpNorm_restrict_eq_of_support_subset hf hs, Measure.restrict_apply_univ,
    ENNReal.toReal_one, div_one] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_schwartz_compact_approx_two_norms {n : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : Space n → ℂ}
    (hfm : AEStronglyMeasurable f volume) (hfp : MemLp f p volume)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x, R < ‖x‖ → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap (Space n) ℂ,
      eLpNorm (f - (g : Space n → ℂ)) p volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (f - (g : Space n → ℂ)) 1 volume ≤ ENNReal.ofReal ε := by
  let D : ℝ≥0∞ := volume (closedBall (0 : Space n) (R + 2)) ^ (1 - 1 / p.toReal)
  have hpR : (1 : ℝ) ≤ p.toReal := by
    simpa using (ENNReal.toReal_mono hpt hp)
  have he : 0 ≤ 1 - 1 / p.toReal := by
    have H := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hpR
    norm_num only [div_one] at H
    linarith
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg he measure_closedBall_lt_top.ne
  obtain ⟨η, hη, hηbound⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := 1 + D) (ENNReal.add_ne_top.mpr ⟨by simp, hD⟩)
    (ε := ⟨ε, hε.le⟩) hε
  have hηbound' : (1 + D) * ENNReal.ofReal η ≤ ENNReal.ofReal ε := by
    convert hηbound using 1
    exact ENNReal.ofReal_eq_coe_nnreal hε.le
  obtain ⟨g, hgzero, hgp⟩ := exists_schwartz_compact_approx hp hpt hfm hfp hR hs hη
  have hs' : Function.support (f - (g : Space n → ℂ)) ⊆ closedBall 0 (R + 2) := by
    intro x hx
    by_contra hn
    have hxR : R + 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hn
    apply hx
    simp only [Pi.sub_apply, hs x (by linarith), hgzero x hxR.le, sub_zero]
  refine ⟨g, hgp.trans ?_, ?_⟩
  · calc
      ENNReal.ofReal η = 1 * ENNReal.ofReal η := (one_mul _).symm
      _ ≤ (1 + D) * ENNReal.ofReal η := mul_le_mul' le_self_add le_rfl
      _ ≤ _ := hηbound'
  · apply (eLpNorm_one_le_compact hp (hfm.sub g.continuous.aestronglyMeasurable) hs').trans
    change eLpNorm (f - (g : Space n → ℂ)) p volume * D ≤ _
    calc
      _ ≤ ENNReal.ofReal η * D := mul_le_mul' hgp le_rfl
      _ ≤ (1 + D) * ENNReal.ofReal η := by
        rw [mul_comm]
        exact mul_le_mul' le_add_self le_rfl
      _ ≤ _ := hηbound'

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0187

noncomputable section WrapFile0275
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff FourierTransform RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_modulate {n : ℕ} (φ : Space n → ℂ) (v x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  refine congrArg₂ (HSMul.hSMul : ℝ → ℂ → ℂ) rfl ?_
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [inner_sub_left,Complex.ofReal_sub]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_angularInverse_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) =
      fun x => OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := funext (angularInverse_modulate φ v)
  rw [he]
  exact eLpNorm_comp_measurePreserving
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).aestronglyMeasurable
    (measurePreserving_sub_right volume v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have hm : Integrable (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) := by
    apply hφ.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    filter_upwards [] with ξ
    simp [Complex.norm_exp]
  rw [eLpNorm_fourierInv_eq_angularInverse hm,eLpNorm_fourierInv_eq_angularInverse hφ]
  exact eLpNorm_angularInverse_modulate hφ v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capTransverse_add {d : ℕ} (x y : Space (d+1)) :
    capTransverse (x+y) = capTransverse x+capTransverse y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem capTransverse_smul {d : ℕ} (c : ℝ) (x : Space (d+1)) :
    capTransverse (c • x) = c • capTransverse x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capLinearPhaseLinear {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →ₗ[ℝ] ℝ where
  toFun := capLinearPhase γ c
  map_add' x y := by
    simp only [capLinearPhase,PiLp.add_apply,capTransverse_add,inner_add_right,add_div]
    ring
  map_smul' a x := by
    simp only [capLinearPhase,PiLp.smul_apply,capTransverse_smul,real_inner_smul_right,
      smul_eq_mul,RingHom.id_apply]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capLinearPhaseCLM {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →L[ℝ] ℝ :=
  (capLinearPhaseLinear γ c).toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_cap_modulate {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : Integrable φ) (t γ : ℝ) (c : Fin d → ℝ) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(t*capLinearPhase γ c ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  let v := (toDual ℝ (Space (d+1))).symm (t • capLinearPhaseCLM γ c)
  have hv (ξ : Space (d+1)) : inner ℝ v ξ = t*capLinearPhase γ c ξ := toDual_symm_apply
  simpa only [hv] using eLpNorm_fourierInv_modulate hφ v

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0275

noncomputable section WrapFile0274
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_capPhaseRemainder {d : ℕ}
    (p : (ℝ × (Fin d → ℝ)) × Space (d+1)) (hp : 0 < p.2 0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) =>
      capPhaseRemainder q.1.1 q.1.2 q.2) p := by
  have haxis : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => capAxis q.1.2) :=
    (contDiff_capAxis d).comp contDiff_fst.snd
  have haxisnorm := haxis.contDiffAt.norm ℝ (capAxis_ne_zero p.1.2)
  have hzero : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2 0) := by
    fun_prop
  have htrans := (contDiff_capTransverse d).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2))
  have htranssq := htrans.norm_sq ℝ
  have hq := (haxis.contDiffAt.inner ℝ htrans.contDiffAt).div haxisnorm
    (norm_ne_zero_iff.mpr (capAxis_ne_zero p.1.2))
  have hneq : angularChartRescale p.1.1 p.1.2 p.2 ≠ 0 := by
    intro he
    have := congrArg (fun z : Space (d+1) => z 0) he
    simpa only [angularChartRescale_zero,PiLp.zero_apply] using hp.ne' this
  have hN := (contDiff_angularChartRescale d).contDiffAt.norm ℝ hneq
  have hr := hzero.contDiffAt.mul haxisnorm
  have hD := hN.add hr
  have hD0 : ‖angularChartRescale p.1.1 p.1.2 p.2‖+p.2 0*‖capAxis p.1.2‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _)
      (mul_pos hp (norm_pos_iff.mpr (capAxis_ne_zero p.1.2))))
  unfold capPhaseRemainder
  exact (htranssq.contDiffAt.div hD hD0).sub
    ((hq.mul (((contDiffAt_const.mul hr).mul hq).add
      (contDiffAt_fst.fst.mul htranssq.contDiffAt))).div (hD.pow 2) (pow_ne_zero 2 hD0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def capWaveFamily {d : ℕ} (b : Space (d+1) → ℂ)
    (p : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1)) : ℂ :=
  angularChartFamily b (p.1.2,p.2) *
    Complex.exp (-Complex.I * (p.1.1*capPhaseRemainder p.1.2.1 p.1.2.2 p.2 : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_capWaveFamily {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) : ContDiff ℝ ∞ (capWaveFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have harg : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      (q.1.2,q.2)) := contDiff_fst.snd.prodMk contDiff_snd
  by_cases hp : 0 < p.2 0
  · have hphase := (contDiffAt_capPhaseRemainder (p.1.2,p.2) hp).comp p harg.contDiffAt
    apply ((contDiff_angularChartFamily hb ha hs).comp harg).contDiffAt.mul
    exact (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_fst.fst.mul hphase))).cexp
  · have hnot : angularChartRescale p.1.2.1 p.1.2.2 p.2 ∉ tsupport b := by
      intro hx
      have := hs _ hx
      rw [angularChartRescale_zero] at this
      exact hp (ha.trans_le this)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      ((contDiff_angularChartRescale d).comp harg).continuous.continuousAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b (angularChartRescale q.1.2.1 q.1.2.2 q.2) = 0 at hq
    simp only [capWaveFamily,angularChartFamily,hq,zero_mul]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0274

noncomputable section WrapFile0051
open OAI.Analysis.Fourier.Wave

open Set Metric Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingLowBump (n : ℕ) : ContDiffBump (0 : Space n) where
  rIn := 8
  rOut := 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingLowCutoff {n : ℕ} (ξ : Space n) : ℂ := smoothingLowBump n ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingAnnularCutoff {n : ℕ} (ξ : Space n) : ℂ :=
  smoothingLowCutoff ((1 / 2 : ℝ) • ξ) - smoothingLowCutoff ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingDyadicScale (j : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicScale_pos (j : ℕ) : 0 < smoothingDyadicScale j := by
  unfold smoothingDyadicScale
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicScale_le_one (j : ℕ) : smoothingDyadicScale j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicScale_succ (j : ℕ) :
    smoothingDyadicScale (j + 1) = (1 / 2 : ℝ) * smoothingDyadicScale j := by
  simp only [smoothingDyadicScale, pow_succ]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_smoothingLowCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingLowCutoff n) :=
  Complex.ofRealCLM.contDiff.comp (smoothingLowBump n).contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_smoothingLowCutoff (n : ℕ) :
    HasCompactSupport (@smoothingLowCutoff n) := by
  exact (smoothingLowBump n).hasCompactSupport.comp_left rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingLowCutoff_eq_one {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingLowCutoff ξ = 1 := by
  have hξ' : ‖ξ‖ ≤ 8 := hξ.trans (by norm_num)
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ')
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_smoothingLowCutoff_le_one {n : ℕ} (ξ : Space n) :
    ‖smoothingLowCutoff ξ‖ ≤ 1 := by
  simpa only [smoothingLowCutoff, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (smoothingLowBump n).nonneg] using
    (smoothingLowBump n).le_one (x := ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_smoothingAnnularCutoff (n : ℕ) :
    ContDiff ℝ ∞ (@smoothingAnnularCutoff n) := by
  have hd : ContDiff ℝ ∞ (fun ξ : Space n ↦ (1 / 2 : ℝ) • ξ) :=
    contDiff_id.const_smul _
  exact ((contDiff_smoothingLowCutoff n).comp hd).sub (contDiff_smoothingLowCutoff n)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_smoothingAnnularCutoff (n : ℕ) :
    HasCompactSupport (@smoothingAnnularCutoff n) :=
  ((hasCompactSupport_smoothingLowCutoff n).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).sub
    (hasCompactSupport_smoothingLowCutoff n)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingAnnularCutoff_eq_zero {n : ℕ} {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one hh,
    smoothingLowCutoff_eq_one hξ, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zero_notMem_tsupport_smoothingAnnularCutoff (n : ℕ) :
    (0 : Space n) ∉ tsupport smoothingAnnularCutoff := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0 : ℝ) < 1)] with ξ hξ
  exact smoothingAnnularCutoff_eq_zero (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothing_dyadic_partition {n : ℕ} (N : ℕ) (ξ : Space n) :
    smoothingLowCutoff ξ +
      ∑ j ∈ Finset.range N, smoothingAnnularCutoff (smoothingDyadicScale j • ξ) =
        smoothingLowCutoff (smoothingDyadicScale N • ξ) := by
  induction N with
  | zero => simp [smoothingDyadicScale]
  | succ N hN =>
    rw [Finset.sum_range_succ, ← add_assoc, hN]
    simp only [smoothingAnnularCutoff, smul_smul, smoothingDyadicScale_succ]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_smoothingLowCutoff_dyadic_eq_one {n : ℕ} (ξ : Space n) :
    ∀ᶠ N : ℕ in atTop, smoothingLowCutoff (smoothingDyadicScale N • ξ) = 1 := by
  have hscale : Tendsto smoothingDyadicScale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun N ↦ smoothingDyadicScale N • ξ) atTop (𝓝 (0 : Space n)) := by
    simpa only [zero_smul] using hscale.smul_const ξ
  filter_upwards [hz.eventually (Metric.ball_mem_nhds (0 : Space n)
    (by norm_num : (0 : ℝ) < 1))] with N hN
  exact smoothingLowCutoff_eq_one (le_of_lt (by
    simpa only [mem_ball, dist_zero_right] using hN))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_smoothing_dyadic_partition {n : ℕ} (ξ : Space n) :
    Tendsto (fun N : ℕ ↦ smoothingLowCutoff ξ +
      ∑ j ∈ Finset.range N, smoothingAnnularCutoff (smoothingDyadicScale j • ξ))
      atTop (𝓝 1) := by
  simp only [smoothing_dyadic_partition]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_smoothingLowCutoff_dyadic_eq_one ξ] with N hN
  exact hN.symm

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0051

noncomputable section WrapFile0240
open Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smoothingDyadicLog (j : ℕ) : ℝ := 1 + Real.log (1 / smoothingDyadicScale j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicLog_eq (j : ℕ) :
    smoothingDyadicLog j = 1 + (j : ℝ) * Real.log 2 := by
  simp [smoothingDyadicLog, smoothingDyadicScale, Real.log_pow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicLog_pos (j : ℕ) : 0 < smoothingDyadicLog j := by
  rw [smoothingDyadicLog_eq]
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicLog_le (j : ℕ) : smoothingDyadicLog j ≤ (j : ℝ) + 1 := by
  rw [smoothingDyadicLog_eq]
  nlinarith [log_two_le_one, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicLog_ge (j : ℕ) :
    Real.log 2 * ((j : ℝ) + 1) ≤ smoothingDyadicLog j := by
  rw [smoothingDyadicLog_eq]
  nlinarith [log_two_le_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingDyadicScale_rpow (j : ℕ) (ε : ℝ) :
    smoothingDyadicScale j ^ ε = ((2 : ℝ)⁻¹ ^ ε) ^ j := by
  rw [smoothingDyadicScale, ← Real.rpow_natCast_mul (by norm_num)]
  rw [mul_comm (j : ℝ) ε, Real.rpow_mul_natCast (by norm_num)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_smoothing_log_rpow {q : ℝ} (hq : q < -1) :
    Summable (fun j : ℕ ↦ smoothingDyadicLog j ^ q) := by
  have hs : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ q) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hq)
  have hc := hs.mul_left (Real.log 2 ^ q)
  apply Summable.of_nonneg_of_le
    (fun j ↦ Real.rpow_nonneg (smoothingDyadicLog_pos j).le q) (fun j ↦ ?_) hc
  calc
    smoothingDyadicLog j ^ q ≤ (Real.log 2 * ((j : ℝ) + 1)) ^ q :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (smoothingDyadicLog_ge j) (by linarith)
    _ = Real.log 2 ^ q * ((j : ℝ) + 1) ^ q :=
      Real.mul_rpow (Real.log_pos (by norm_num)).le (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_smoothing_log_weights (A : ℕ) {B : ℝ} (hB : (A : ℝ) + 1 < B) :
    Summable (fun j : ℕ ↦ smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B)) := by
  have he (j : ℕ) : smoothingDyadicLog j ^ A * smoothingDyadicLog j ^ (-B) =
      smoothingDyadicLog j ^ ((A : ℝ) - B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (smoothingDyadicLog_pos j)]
    congr 1
  simp_rw [he]
  exact summable_smoothing_log_rpow (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_shifted_pow_mul_geometric (A : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ A * r ^ j) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one A
    (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr])
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left r⁻¹
  convert ht using 1
  funext j
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_smoothing_sobolev_weights (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun j : ℕ ↦ smoothingDyadicScale j ^ ε * smoothingDyadicLog j ^ A) := by
  let r : ℝ := (2 : ℝ)⁻¹ ^ ε
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hs := summable_shifted_pow_mul_geometric A hr hr1
  apply Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (smoothingDyadicScale_pos j).le ε)
      (pow_nonneg (smoothingDyadicLog_pos j).le A)) (fun j ↦ ?_) hs
  rw [smoothingDyadicScale_rpow]
  change r ^ j * smoothingDyadicLog j ^ A ≤ ((j : ℝ) + 1) ^ A * r ^ j
  rw [mul_comm (r ^ j)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (smoothingDyadicLog_pos j).le (smoothingDyadicLog_le j) A)
    (pow_nonneg hr.le j)

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0240

noncomputable section WrapFile0242
open OAI.Analysis.Fourier.Wave

open Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingLowCutoff_eq_one_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingLowCutoff ξ = 1 := by
  have h := (smoothingLowBump n).one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingLowCutoff_eq_zero_of_sixteen_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 16 ≤ ‖ξ‖) : smoothingLowCutoff ξ = 0 := by
  have h := (smoothingLowBump n).zero_of_le_dist (by
    simpa only [dist_zero_right, smoothingLowBump] using hξ)
  simp only [smoothingLowCutoff, h, Complex.ofReal_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingAnnularCutoff_eq_zero_of_norm_le_eight {n : ℕ} {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 8) : smoothingAnnularCutoff ξ = 0 := by
  have hh : ‖(1 / 2 : ℝ) • ξ‖ ≤ 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_nonneg ξ]
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_one_of_norm_le_eight hh,
    smoothingLowCutoff_eq_one_of_norm_le_eight hξ, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm {n : ℕ} {ξ : Space n}
    (hξ : 32 ≤ ‖ξ‖) : smoothingAnnularCutoff ξ = 0 := by
  have hh : 16 ≤ ‖(1 / 2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  simp only [smoothingAnnularCutoff, smoothingLowCutoff_eq_zero_of_sixteen_le_norm hh,
    smoothingLowCutoff_eq_zero_of_sixteen_le_norm (by linarith : 16 ≤ ‖ξ‖), sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_smoothingAnnularCutoff_subset (n : ℕ) :
    tsupport (@smoothingAnnularCutoff n) ⊆ {ξ : Space n | 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32} := by
  apply closure_minimal _
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  intro ξ hξ
  change 8 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 32
  constructor
  · by_contra! hsmall
    exact hξ (smoothingAnnularCutoff_eq_zero_of_norm_le_eight hsmall.le)
  · by_contra! hlarge
    exact hξ (smoothingAnnularCutoff_eq_zero_of_thirtyTwo_le_norm hlarge.le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smoothing_enlarged_cutoff (n : ℕ) :
    ∃ χ : Space n → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (0 : Space n) ∉ tsupport χ ∧
      (∀ ξ, smoothingAnnularCutoff ξ ≠ 0 → χ ξ = 1) ∧
      (∀ ξ, ‖ξ‖ ≤ 4 → χ ξ = 0) := by
  obtain ⟨χ, hχ, hc, hz, hone, hband⟩ := OAI.Analysis.Fourier.BochnerRiesz.exists_annular_cutoff
    (n := n) (a := 4) (b := 8) (c := 32) (d := 64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨χ, hχ, hc, hz, ?_, ?_⟩
  · intro ξ hξ
    have h := tsupport_smoothingAnnularCutoff_subset n (subset_closure hξ)
    exact hone ξ h.1 h.2
  · intro ξ hξ
    by_contra hn
    exact (not_lt_of_ge hξ) (hband ξ hn).1

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0242

noncomputable section WrapFile2010
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jointChartMapGroup (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance jointChartMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) := inferInstance

variable {V E X Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def composeChartCurvature (A : E →L[ℝ] X) (B : E →L[ℝ] E →L[ℝ] X)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) : V →L[ℝ] V →L[ℝ] X :=
  ((ContinuousLinearMap.compL ℝ V E X).flip J).comp (B.comp J) +
    ((ContinuousLinearMap.compL ℝ V E X) A).comp K

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem composeChartCurvature_apply
    (A : E →L[ℝ] X) (B : E →L[ℝ] E →L[ℝ] X)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) (v w : V) :
    composeChartCurvature A B J K v w = B (J v) (J w) + A (K v w) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_composeChartCurvature {S : Set Z} {q : ℕ∞ω}
    {A : Z → E →L[ℝ] X} {B : Z → E →L[ℝ] E →L[ℝ] X}
    {J : Z → V →L[ℝ] E} {K : Z → V →L[ℝ] V →L[ℝ] E}
    (hA : ContDiffOn ℝ q A S) (hB : ContDiffOn ℝ q B S)
    (hJ : ContDiffOn ℝ q J S) (hK : ContDiffOn ℝ q K S) :
    ContDiffOn ℝ q (fun z => composeChartCurvature (A z) (B z) (J z) (K z)) S := by
  have hl := (ContinuousLinearMap.compL ℝ V E X).flip.contDiff.comp_contDiffOn hJ
  have hr := hB.clm_comp hJ
  have hp := (ContinuousLinearMap.compL ℝ V E X).contDiff.comp_contDiffOn hA
  exact (hl.clm_comp hr).add (hp.clm_comp hK)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_composeChartCurvature {q : ℕ∞ω}
    {A : Z → E →L[ℝ] X} {B : Z → E →L[ℝ] E →L[ℝ] X}
    {J : Z → V →L[ℝ] E} {K : Z → V →L[ℝ] V →L[ℝ] E}
    (hA : ContDiff ℝ q A) (hB : ContDiff ℝ q B)
    (hJ : ContDiff ℝ q J) (hK : ContDiff ℝ q K) :
    ContDiff ℝ q (fun z => composeChartCurvature (A z) (B z) (J z) (K z)) := by
  exact contDiffOn_univ.mp (contDiffOn_composeChartCurvature
    hA.contDiffOn hB.contDiffOn hJ.contDiffOn hK.contDiffOn)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scalar_jets_of_chart_inverse
    {u : E → ℝ} {G : X → E} {P : E → X} {x : X}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G x)] id) :
    (fderiv ℝ (u ∘ G) x).comp (fderiv ℝ P (G x)) = fderiv ℝ u (G x) ∧
    ∀ v w : E,
      fderiv ℝ (fderiv ℝ (u ∘ G)) x
          (fderiv ℝ P (G x) v) (fderiv ℝ P (G x) w) +
        fderiv ℝ (u ∘ G) x (fderiv ℝ (fderiv ℝ P) (G x) v w) =
      fderiv ℝ (fderiv ℝ u) (G x) v w := by
  have hf : ContDiffAt ℝ 2 (u ∘ G) (P (G x)) := by
    rw [hPG]
    exact hu.comp x hG
  have he : (fun y => (u ∘ G) (P y)) =ᶠ[𝓝 (G x)] u := by
    filter_upwards [hGP] with y hy
    change u (G (P y)) = u y
    rw [hy]
    rfl
  constructor
  · have hd := fderiv_fun_comp (G x) (hf.differentiableAt (by norm_num))
      (hP.differentiableAt (by norm_num))
    rw [hPG] at hd
    exact hd.symm.trans he.fderiv_eq
  · intro v w
    have hdd := OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf hP v w
    rw [hPG] at hdd
    exact hdd.symm.trans (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v w)
      (he.fderiv.fderiv_eq))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scalar_secondJet_chart_identity
    {u : E → ℝ} {G : X → E} {P : E → X} {x : X}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x)
    (hP : ContDiffAt ℝ 2 P (G x)) (hPG : P (G x) = x)
    (hGP : (fun y => G (P y)) =ᶠ[𝓝 (G x)] id)
    (J : V →L[ℝ] E) (K : V →L[ℝ] V →L[ℝ] E) (v w : V) :
    fderiv ℝ (fderiv ℝ (u ∘ G)) x
        (((fderiv ℝ P (G x)).comp J) v) (((fderiv ℝ P (G x)).comp J) w) +
      fderiv ℝ (u ∘ G) x
        (composeChartCurvature (fderiv ℝ P (G x))
          (fderiv ℝ (fderiv ℝ P) (G x)) J K v w) =
    fderiv ℝ (fderiv ℝ u) (G x) (J v) (J w) + fderiv ℝ u (G x) (K v w) := by
  obtain ⟨hfirst,hsecond⟩ := scalar_jets_of_chart_inverse hu hG hP hPG hGP
  simp only [composeChartCurvature_apply, ContinuousLinearMap.comp_apply, map_add]
  rw [← add_assoc, hsecond]
  exact congrArg (fun t => fderiv ℝ (fderiv ℝ u) (G x) (J v) (J w) + t)
    (congrArg (fun L : E →L[ℝ] ℝ => L (K v w)) hfirst)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_jacobian_surjective
    {G : X → E} {P : E → X} {x : X}
    (hG : DifferentiableAt ℝ G x) (hP : DifferentiableAt ℝ P (G x))
    (hPG : (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (J : V →L[ℝ] E) (hJ : Function.Surjective J) :
    Function.Surjective ((fderiv ℝ P (G x)).comp J) := by
  have he : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ X := by
    rw [← fderiv_comp x hP hG]
    simpa only [Function.comp_def, fderiv_id] using hPG.fderiv_eq (𝕜 := ℝ)
  intro y
  obtain ⟨v,hv⟩ := hJ (fderiv ℝ G x y)
  refine ⟨v,?_⟩
  change fderiv ℝ P (G x) (J v) = y
  rw [hv]
  exact congrArg (fun L : X →L[ℝ] X => L y) he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile2010

noncomputable section WrapFile2011
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {V E X Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def jointChartJacobian (P : E → X) (G : X → E) (J : Z × E → V →L[ℝ] E)
    (q : Z × X) : V →L[ℝ] X :=
  (fderiv ℝ P (G q.2)).comp (J (q.1,G q.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def jointChartCurvature (P : E → X) (G : X → E)
    (J : Z × E → V →L[ℝ] E) (K : Z × E → V →L[ℝ] V →L[ℝ] E)
    (q : Z × X) : V →L[ℝ] V →L[ℝ] X :=
  composeChartCurvature (fderiv ℝ P (G q.2)) (fderiv ℝ (fderiv ℝ P) (G q.2))
    (J (q.1,G q.2)) (K (q.1,G q.2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def jointChartBackground (G : X → E) (Bg : Z × E → V →L[ℝ] V →L[ℝ] ℝ)
    (q : Z × X) : V →L[ℝ] V →L[ℝ] ℝ := Bg (q.1,G q.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def jointChartLoad (G : X → E) (load : Z × E → ℝ) (q : Z × X) : ℝ :=
  load (q.1,G q.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_jointChartJacobian {P : E → X} {G : X → E}
    {J : Z × E → V →L[ℝ] E}
    (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G) (hJ : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (jointChartJacobian P G J) := by
  have hg : ContDiff ℝ ∞ (fun q : Z × X => G q.2) := hG.comp contDiff_snd
  have hA := (hP.fderiv_right (m := ∞) (by simp)).comp hg
  have hJ' := hJ.comp (contDiff_fst.prodMk hg)
  exact hA.clm_comp hJ'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_jointChartCurvature {P : E → X} {G : X → E}
    {J : Z × E → V →L[ℝ] E} {K : Z × E → V →L[ℝ] V →L[ℝ] E}
    (hP : ContDiff ℝ ∞ P) (hG : ContDiff ℝ ∞ G)
    (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (jointChartCurvature P G J K) := by
  have hD := hP.fderiv_right (m := ∞) (by simp)
  have hDD := hD.fderiv_right (m := ∞) (by simp)
  have hg : ContDiff ℝ ∞ (fun q : Z × X => G q.2) := hG.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun q : Z × X => (q.1,G q.2)) := contDiff_fst.prodMk hg
  exact contDiff_composeChartCurvature (hD.comp hg) (hDD.comp hg)
    (hJ.comp hq) (hK.comp hq)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_jointChartBackground {G : X → E}
    {Bg : Z × E → V →L[ℝ] V →L[ℝ] ℝ}
    (hG : ContDiff ℝ ∞ G) (hBg : ContDiff ℝ ∞ Bg) :
    ContDiff ℝ ∞ (jointChartBackground G Bg) :=
  hBg.comp (contDiff_fst.prodMk (hG.comp contDiff_snd))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_jointChartLoad {G : X → E} {load : Z × E → ℝ}
    (hG : ContDiff ℝ ∞ G) (hl : ContDiff ℝ ∞ load) :
    ContDiff ℝ ∞ (jointChartLoad G load) :=
  hl.comp (contDiff_fst.prodMk (hG.comp contDiff_snd))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jointChartJacobian_surjective {P : E → X} {G : X → E}
    (J : Z × E → V →L[ℝ] E) {q : Z × X}
    (hG : DifferentiableAt ℝ G q.2) (hP : DifferentiableAt ℝ P (G q.2))
    (hi : (fun y => P (G y)) =ᶠ[𝓝 q.2] id)
    (hJ : Function.Surjective (J (q.1,G q.2))) :
    Function.Surjective (jointChartJacobian P G J q) :=
  chart_jacobian_surjective hG hP hi _ hJ

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile2011

noncomputable section WrapFile0256
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

open OAI.Analysis.Fourier.WavePackets

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def waveKernel {n : ℕ} (φ : Space n → ℂ) (h t : ℝ) (x : Space n) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h t x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_waveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (h t : ℝ) :
    Continuous (waveKernel φ h t) := by
  have hc : Continuous (fun z : ℝ × Space n => OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h z.1 z.2) :=
    OAI.Analysis.Fourier.WavePackets.continuous_semiclassicalWaveKernel_spacetime (E := Space n) (μ := volume) hφ hs h
  have ht : Continuous (fun x : Space n => (t,x)) := continuous_const.prodMk continuous_id
  simpa only [waveKernel, Function.comp_def] using!
    (hc.comp ht).const_mul ((((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_eq_convolveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f : Space n → ℂ} (hf : Integrable f) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f = OAI.Analysis.Fourier.SquareFunction.convolveKernel (waveKernel φ h t) f := by
  funext x
  rw [(OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2]
  unfold OAI.Analysis.Fourier.SquareFunction.convolveKernel waveKernel
  simp_rw [smul_eq_mul, ← mul_assoc, mul_comm (f _) (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹,
    mul_assoc, mul_comm (f _) (OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel _ _ _ _ _)]
  rw [integral_const_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_add {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (t : ℝ) {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (fun y => f y + g y) x =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f x + OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t g x := by
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t (f + g) x = _
  rw [(OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t (hf.add hg) x).2,
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).2,
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).2]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hf x).1
    (OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_integral_kernel hφ hs hh t hg x).1, mul_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_frequencyWave {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) :
    Measurable (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) := by
  have H : Measurable (fun z : ℝ × Space n => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.1 f z.2) :=
    OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime (n := n) hφ hs hh hf hi
  simpa only [Function.comp_def, Prod.swap] using
    H.comp (show Measurable (Prod.swap : Space n × ℝ → ℝ × Space n) from measurable_swap)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWave_annularProject {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (OAI.Analysis.Fourier.BochnerRiesz.annularProject φ h f) = OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BochnerRiesz.angularFourier_annularProject hφ hs hh]
  exact (mul_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyWave_two {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2
        (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal A * eLpNorm f 2 volume := by
  obtain ⟨A,hA,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.annularProject_uniform_bound hφ hs
  refine ⟨A,hA,?_⟩
  intro h hh f
  have he : (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) =
      fun z => OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (OAI.Analysis.Fourier.BochnerRiesz.annularProject φ h f) z.1 := by
    funext z
    exact congrFun (halfWave_annularProject hφ hs hh f z.2).symm z.1
  rw [he]
  refine ⟨OAI.Analysis.Fourier.LocalSmoothing.memLp_halfWaveIntegral_spacetime_two _, ?_⟩
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral_spacetime_eLpNorm_two]
  exact hbound h hh f 2 (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyWave_slice_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) (t : ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h t f) p volume ≤
      eLpNorm (waveKernel φ h t) 1 volume * eLpNorm f p volume := by
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh t hi]
  exact OAI.Analysis.Fourier.SquareFunction.eLpNorm_convolveKernel_le (continuous_waveKernel hφ hs h t) hf hp hpt

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0256

noncomputable section WrapFile0247
open OAI.Analysis.Fourier.Wave

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace OAI.Analysis.Fourier.BesselPotential

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def annularLogBase {n : ℕ} (z : (ℝ × ℝ) × Space n) : ℝ :=
  Real.log (2*z.1.1^2 + Real.sqrt (z.1.1^4 + ‖z.2‖^2))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def annularLogBlend {n : ℕ} (z : (ℝ × ℝ) × Space n) : ℝ :=
  Real.cos z.1.2 ^ 2 + Real.sin z.1.2 ^ 2 * annularLogBase z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def annularLogSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (s B : ℝ)
    (z : (ℝ × ℝ) × Space n) : ℂ :=
  (((z.1.1^4 + ‖z.2‖^2)^(-s/2) * annularLogBlend z ^ (-B) : ℝ) : ℂ) * χ z.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogBase_pos {n : ℕ} (z : (ℝ × ℝ) × Space n)
    (hz : 1 < ‖z.2‖) : 0 < annularLogBase z := by
  have hs : ‖z.2‖ ≤ Real.sqrt (z.1.1^4 + ‖z.2‖^2) := by
    calc
      ‖z.2‖ = Real.sqrt (‖z.2‖^2) := (Real.sqrt_sq (norm_nonneg z.2)).symm
      _ ≤ _ := Real.sqrt_le_sqrt
        (le_add_of_nonneg_left (show (0:ℝ) ≤ z.1.1^4 by positivity))
  apply Real.log_pos
  linarith [sq_nonneg z.1.1]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogBlend_pos {n : ℕ} (z : (ℝ × ℝ) × Space n)
    (hz : 1 < ‖z.2‖) : 0 < annularLogBlend z := by
  have hl := annularLogBase_pos z hz
  have hi := Real.cos_sq_add_sin_sq z.1.2
  dsimp only [annularLogBlend]
  by_cases hs : Real.sin z.1.2 = 0
  · simpa only [hs,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] using
      (show 0 < Real.cos z.1.2 ^ 2 by nlinarith)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hs) hl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_annularLogSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (s B : ℝ) :
    tsupport (annularLogSobolevSymbol χ s B) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial,?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : (ℝ × ℝ) × Space n =>
      (((z.1.1^4 + ‖z.2‖^2)^(-s/2) * annularLogBlend z ^ (-B) : ℝ) : ℂ)) hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_annularLogSobolevSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (haway : ∀ ξ ∈ tsupport χ, 1 < ‖ξ‖) (s B : ℝ) :
    ContDiff ℝ ∞ (annularLogSobolevSymbol χ s B) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hnorm := haway z.2 hz
    have hb : 0 < z.1.1^4 + ‖z.2‖^2 := add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos (by linarith))
    have hd : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space n =>
        z.1.1^4 + ‖z.2‖^2) z :=
      (contDiffAt_fst.fst.pow 4).add (ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_snd)
    have hr := hd.sqrt hb.ne'
    have hh : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × Space n =>
        2*z.1.1^2 + Real.sqrt (z.1.1^4 + ‖z.2‖^2)) z :=
      (contDiffAt_const.mul (contDiffAt_fst.fst.pow 2)).add hr
    have hhpos : 0 < 2*z.1.1^2 + Real.sqrt (z.1.1^4 + ‖z.2‖^2) := add_pos_of_nonneg_of_pos (by positivity) (Real.sqrt_pos.mpr hb)
    have hlog : ContDiffAt ℝ ∞ annularLogBase z := hh.log hhpos.ne'
    have hblend : ContDiffAt ℝ ∞ annularLogBlend z :=
      (contDiffAt_fst.snd.cos.pow 2).add
        ((contDiffAt_fst.snd.sin.pow 2).mul hlog)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((hd.rpow_const_of_ne hb.ne').mul
        (hblend.rpow_const_of_ne (annularLogBlend_pos z hnorm).ne'))).mul
      (hχ.contDiffAt.comp z contDiffAt_snd)
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
      (continuous_snd.tendsto z)
    have hzero : annularLogSobolevSymbol χ s B =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [he] with q hq
      change χ q.2 = 0 at hq
      simp only [annularLogSobolevSymbol,hq,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogSobolevSymbol_uniform_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (haway : ∀ ξ ∈ tsupport χ, 1 < ‖ξ‖) (s B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (Real.pi/2),
      ∀ h : ℝ, 0 < h → ∀ f : Space n → ℂ, Integrable f →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => annularLogSobolevSymbol χ s B (q,ξ))
        h 0 f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume :=
  OAI.Analysis.Fourier.BochnerRiesz.uniform_frequencyHalfWave_zero_bound (isCompact_Icc.prod isCompact_Icc) hc
    (contDiff_annularLogSobolevSymbol hχ haway s B)
    (tsupport_annularLogSobolevSymbol χ s B)

end OAI.Analysis.Fourier.BesselPotential
end
end WrapFile0247

noncomputable section WrapFile0248
open OAI.Analysis.Fourier.Wave

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace OAI.Analysis.Fourier.BesselPotential

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def annularLogScale (h : ℝ) : ℝ := 1+Real.log (1/h)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def annularLogParameter (h : ℝ) : ℝ × ℝ :=
  (Real.sqrt h,Real.arcsin (Real.sqrt (annularLogScale h)⁻¹))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogScale_one_le {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) :
    1 ≤ annularLogScale h := by
  have hi : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by simpa using hone)
  exact le_add_of_nonneg_right (Real.log_nonneg hi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogParameter_mem {h : ℝ} (_ : 0 < h) (hone : h ≤ 1) :
    annularLogParameter h ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (Real.pi/2) := by
  refine ⟨⟨Real.sqrt_nonneg h,?_⟩,
    ⟨Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _),Real.arcsin_le_pi_div_two _⟩⟩
  change Real.sqrt h ≤ 1
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hone

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogParameter_sin_sq {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) :
    Real.sin (annularLogParameter h).2 ^ 2 = (annularLogScale h)⁻¹ := by
  have hL := annularLogScale_one_le hh hone
  have hi : 0 ≤ (annularLogScale h)⁻¹ := inv_nonneg.mpr (by linarith)
  have his : (annularLogScale h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hs : Real.sqrt (annularLogScale h)⁻¹ ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt his
  dsimp only [annularLogParameter]
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((annularLogScale h)⁻¹)]) hs,
    Real.sq_sqrt hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogParameter_radial {n : ℕ} {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    (annularLogParameter h).1^4 + ‖h • ξ‖^2 = h^2 * (1+‖ξ‖^2) := by
  have hs : (Real.sqrt h)^4 = h^2 := by
    calc
      (Real.sqrt h)^4 = ((Real.sqrt h)^2)^2 := by ring
      _ = h^2 := by rw [Real.sq_sqrt hh.le]
  dsimp only [annularLogParameter]
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogBase_scaling {n : ℕ} {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    annularLogBase (annularLogParameter h,h • ξ) =
      Real.log h + Real.log (2+Real.sqrt (1+‖ξ‖^2)) := by
  unfold annularLogBase
  rw [annularLogParameter_radial hh]
  change Real.log (2*(Real.sqrt h)^2 + Real.sqrt (h^2*(1+‖ξ‖^2))) = _
  rw [Real.sq_sqrt hh.le,Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq hh.le]
  have he : 2*h+h*Real.sqrt (1+‖ξ‖^2) = h*(2+Real.sqrt (1+‖ξ‖^2)) := by ring
  rw [he,Real.log_mul hh.ne' (by positivity)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularLogBlend_scaling {n : ℕ} {h : ℝ} (hh : 0 < h) (hone : h ≤ 1)
    (ξ : Space n) :
    annularLogBlend (annularLogParameter h,h • ξ) =
      Real.log (2+Real.sqrt (1+‖ξ‖^2)) / annularLogScale h := by
  have hs := annularLogParameter_sin_sq hh hone
  have hc : Real.cos (annularLogParameter h).2^2 = 1-(annularLogScale h)⁻¹ := by
    linarith [Real.cos_sq_add_sin_sq (annularLogParameter h).2]
  have hscale : annularLogScale h = 1-Real.log h := by
    simp [annularLogScale,one_div,Real.log_inv,sub_eq_add_neg]
  have hne : annularLogScale h ≠ 0 := ne_of_gt (by linarith [annularLogScale_one_le hh hone])
  dsimp only [annularLogBlend]
  rw [hc,hs,annularLogBase_scaling hh]
  field_simp
  nlinarith

end OAI.Analysis.Fourier.BesselPotential
end
end WrapFile0248

noncomputable section WrapFile0249
open OAI.Analysis.Fourier.Wave

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace OAI.Analysis.Fourier.BesselPotential

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_annular_log_bessel_symbol {n : ℕ} (χ : Space n → ℂ) (s B : ℝ)
    {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) (ξ : Space n) :
    (h^s * annularLogScale h ^ (-B) : ℝ) •
      (annularLogSobolevSymbol χ s B (annularLogParameter h,h • ξ) *
        (((1+‖ξ‖^2)^(s/2) * Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) •
          (1 : ℂ))) = χ (h • ξ) := by
  have hr : 0 < 1+‖ξ‖^2 := by positivity
  have hl : 0 < Real.log (2+Real.sqrt (1+‖ξ‖^2)) :=
    Real.log_pos (by linarith [Real.sqrt_nonneg (1+‖ξ‖^2)])
  have hL : 0 < annularLogScale h :=
    lt_of_lt_of_le zero_lt_one (annularLogScale_one_le hh hone)
  have hpow : (h^2 : ℝ)^(-s/2) = h^(-s) := by
    rw [← Real.rpow_natCast_mul hh.le]
    congr 1
    ring
  have h₁ : (h^s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh s).ne'
  have h₂ : ((1+‖ξ‖^2)^(s/2) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have h₃ : (Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hl B).ne'
  have h₄ : (annularLogScale h ^ B : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL B).ne'
  rw [annularLogSobolevSymbol,annularLogParameter_radial hh,
    annularLogBlend_scaling hh hone,Real.mul_rpow (sq_nonneg h) hr.le,hpow,
    Real.div_rpow hl.le hL.le,show -s/2 = -(s/2) by ring]
  simp only [Real.rpow_neg hh.le,Real.rpow_neg hr.le,Real.rpow_neg hl.le,
    Real.rpow_neg hL.le,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_inv,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr h₁,Complex.ofReal_ne_zero.mpr h₂,
    Complex.ofReal_ne_zero.mpr h₃,Complex.ofReal_ne_zero.mpr h₄]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_eq_inverse_log_bessel {n : ℕ} (χ : Space n → ℂ) (s B : ℝ)
    {h : ℝ} (hh : 0 < h) (hone : h ≤ 1) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f x = (h^s * annularLogScale h^(-B)) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => annularLogSobolevSymbol χ s B (annularLogParameter h,ξ))
        h 0 (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave,zero_mul,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul]
  rw [← OAI.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real]
  congr 1
  funext ξ
  rw [angularFourier_logBesselPotential]
  have hc := inverse_annular_log_bessel_symbol χ s B hh hone ξ
  simp only [Complex.real_smul,mul_one] at hc ⊢
  calc
    χ (h • ξ) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ =
      ((h^s * annularLogScale h^(-B) : ℝ) : ℂ) *
        (annularLogSobolevSymbol χ s B (annularLogParameter h,h • ξ) *
          (((1+‖ξ‖^2)^(s/2) * Real.log (2+Real.sqrt (1+‖ξ‖^2))^B : ℝ) : ℂ)) *
        OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by rw [hc]
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularProject_inverse_log_bessel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (haway : ∀ ξ ∈ tsupport χ, 1 < ‖ξ‖) (s B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume ≤
        ENNReal.ofReal (C*h^s*(1+Real.log (1/h))^(-B)) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume := by
  obtain ⟨C,hC,hbound⟩ := annularLogSobolevSymbol_uniform_bound hχ hc haway s B
  refine ⟨C,hC,?_⟩
  intro h hh hone f p hp hptop
  have hint : Integrable (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) := by
    rw [← logBesselPotentialSchwartz_eq]
    exact (logBesselPotentialSchwartz s B f).integrable
  have heq : (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f : Space n → ℂ) =
      (h^s * annularLogScale h^(-B)) •
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ => annularLogSobolevSymbol χ s B (annularLogParameter h,ξ))
          h 0 (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) := by
    funext x
    rw [OAI.Analysis.Fourier.BochnerRiesz.annularProject_eq_frequencyHalfWave hχ hc hh]
    exact frequencyHalfWave_eq_inverse_log_bessel χ s B hh hone f x
  have hn : 0 ≤ h^s * annularLogScale h^(-B) := mul_nonneg
    (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (by linarith [annularLogScale_one_le hh hone]) _)
  rw [heq,eLpNorm_const_smul,Real.enorm_eq_ofReal hn]
  calc
    _ ≤ ENNReal.ofReal (h^s * annularLogScale h^(-B)) *
        (ENNReal.ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume) :=
      mul_le_mul' le_rfl (hbound _ (annularLogParameter_mem hh hone) h hh _ hint p hp hptop)
    _ = _ := by
      rw [← mul_assoc,← ENNReal.ofReal_mul hn]
      congr 2
      unfold annularLogScale
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_gt_one_of_mem_tsupport_vanishing_two {n : ℕ} {χ : Space n → ℂ}
    (hsmall : ∀ ξ, ‖ξ‖ ≤ 2 → χ ξ = 0) {ξ : Space n} (hξ : ξ ∈ tsupport χ) :
    1 < ‖ξ‖ := by
  by_contra! hn
  have hnear : ∀ᶠ η in 𝓝 ξ, ‖η‖ < 2 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖ξ‖ < 2 by linarith)
  have hzero : χ =ᶠ[𝓝 ξ] 0 := hnear.mono fun η hη => hsmall η hη.le
  exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularProject_inverse_log_bessel_bound_of_vanishing {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsmall : ∀ ξ, ‖ξ‖ ≤ 2 → χ ξ = 0) (s B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ, ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.annularProject χ h f) p volume ≤
        ENNReal.ofReal (C*h^s*(1+Real.log (1/h))^(-B)) *
          eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) p volume :=
  annularProject_inverse_log_bessel_bound hχ hc
    (fun _ hξ => norm_gt_one_of_mem_tsupport_vanishing_two hsmall hξ) s B

end OAI.Analysis.Fourier.BesselPotential
end
end WrapFile0249
