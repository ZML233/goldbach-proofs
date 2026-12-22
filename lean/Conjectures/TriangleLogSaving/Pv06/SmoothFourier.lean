import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.TriangleLogSaving.Pv06

open Real MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff Topology

noncomputable section

/-- Even extension `t ↦ ψ |t|` of a smooth cutoff `ψ` that equals `1` on `[0, 0.47]` and `0` on `[0.48, ∞)`. -/
def psiExt (ψ : ℝ → ℝ) (t : ℝ) : ℝ := ψ |t|

lemma psiExt_eq_of_nonneg (ψ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : psiExt ψ t = ψ t := by
  simp [psiExt, abs_of_nonneg ht]

lemma psiExt_hasCompactSupport {ψ : ℝ → ℝ}
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) :
    HasCompactSupport (fun t : ℝ => (psiExt ψ t : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(0.48 : ℝ)) (b := 0.48)) ?_
  intro t ht
  by_contra hnot
  have habs : (0.48 : ℝ) ≤ |t| := by
    by_contra hlt
    push Not at hlt
    have hle := abs_le.mp hlt.le
    exact hnot ⟨hle.1, hle.2⟩
  exact ht (by simp [psiExt, hψ0 |t| habs])

lemma psiExt_contDiff_real {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1) :
    ContDiff ℝ ∞ (psiExt ψ) := by
  have hψ_inf : ContDiff ℝ ∞ ψ := contDiff_infty.mpr hψ_smooth
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : psiExt ψ =ᶠ[𝓝 t] fun s : ℝ => ψ (-s) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [psiExt, abs_of_neg (Set.mem_Iio.mp hs)]
    exact (hψ_inf.comp contDiff_neg).contDiffAt.congr_of_eventuallyEq hev
  · have hev : psiExt ψ =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : -(0.47 : ℝ) < 0) (by norm_num : (0 : ℝ) < 0.47)] with s hs
      have habs : |s| ≤ 0.47 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
      exact hψ1 |s| (abs_nonneg s) habs
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : psiExt ψ =ᶠ[𝓝 t] ψ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [psiExt, abs_of_pos (Set.mem_Ioi.mp hs)]
    exact hψ_inf.contDiffAt.congr_of_eventuallyEq hev

lemma psiExt_contDiff_complex {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1) :
    ContDiff ℝ ∞ (fun t : ℝ => (psiExt ψ t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (psiExt_contDiff_real hψ_smooth hψ1)

/-- Fourier transform of the even smooth extension `psiExt ψ`. -/
def psiHat (ψ : ℝ → ℝ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, (psiExt ψ t : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * t * u : ℝ) : ℂ))

private def psiSchwartz {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) : 𝓢(ℝ, ℂ) :=
  (psiExt_hasCompactSupport hψ0).toSchwartzMap (psiExt_contDiff_complex hψ_smooth hψ1)

lemma psiHat_eq_fourier {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (u : ℝ) :
    (𝓕 (psiSchwartz hψ_smooth hψ1 hψ0)) u = psiHat ψ u := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  have hi : inner ℝ t u = t * u := by simp [inner, mul_comm]
  rw [hi, smul_eq_mul, mul_comm]
  change (psiExt ψ t : ℂ) * Complex.exp (↑(-2 * Real.pi * (t * u)) * Complex.I) =
    (psiExt ψ t : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * t * u : ℝ) : ℂ))
  congr 2
  push_cast
  ring

lemma psiHat_continuous {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) :
    Continuous (psiHat ψ) := by
  have heq : psiHat ψ = fun u => (𝓕 (psiSchwartz hψ_smooth hψ1 hψ0)) u :=
    funext (fun u => (psiHat_eq_fourier hψ_smooth hψ1 hψ0 u).symm)
  rw [heq]
  exact (𝓕 (psiSchwartz hψ_smooth hψ1 hψ0)).continuous

lemma psiHat_decay {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (A : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, ‖psiHat ψ u‖ ≤ M / (1 + |u|) ^ A := by
  let fg : 𝓢(ℝ, ℂ) := 𝓕 (psiSchwartz hψ_smooth hψ1 hψ0)
  have heq : psiHat ψ = (fg : ℝ → ℂ) :=
    funext (fun u => (psiHat_eq_fourier hψ_smooth hψ1 hψ0 u).symm)
  obtain ⟨C0, hC0, hb0⟩ := fg.decay 0 0
  obtain ⟨CA, hCA, hbA⟩ := fg.decay A 0
  refine ⟨(2 : ℝ) ^ A * (C0 + CA) + 1, by positivity, fun u => ?_⟩
  have h0 : ‖psiHat ψ u‖ ≤ C0 := by
    rw [heq]
    simpa [norm_iteratedFDeriv_zero] using hb0 u
  have hA : |u| ^ A * ‖psiHat ψ u‖ ≤ CA := by
    rw [heq]
    simpa [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using hbA u
  rw [le_div_iff₀ (by positivity)]
  have hpow : (1 + |u|) ^ A ≤ (2 : ℝ) ^ A * (1 + |u| ^ A) := by
    by_cases hu : |u| ≤ 1
    · have h1 : (1 + |u|) ^ A ≤ (2 : ℝ) ^ A := pow_le_pow_left₀ (by positivity) (by linarith) A
      have h2 : (1 : ℝ) ≤ 1 + |u| ^ A := le_add_of_nonneg_right (by positivity)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) A]
    · push Not at hu
      have h1 : (1 + |u|) ^ A ≤ (2 * |u|) ^ A := pow_le_pow_left₀ (by positivity) (by linarith) A
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hsum : (1 + |u| ^ A) * ‖psiHat ψ u‖ ≤ C0 + CA := by
    rw [add_mul, one_mul]; linarith
  calc ‖psiHat ψ u‖ * (1 + |u|) ^ A
      = (1 + |u|) ^ A * ‖psiHat ψ u‖ := mul_comm _ _
    _ ≤ ((2 : ℝ) ^ A * (1 + |u| ^ A)) * ‖psiHat ψ u‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ A * ((1 + |u| ^ A) * ‖psiHat ψ u‖) := by ring
    _ ≤ (2 : ℝ) ^ A * (C0 + CA) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 : ℝ) ^ A * (C0 + CA) + 1 := by linarith

lemma psiHat_integrable_weighted {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (k : ℕ) :
    Integrable (fun u : ℝ => ‖psiHat ψ u‖ * (1 + |u|) ^ k) := by
  obtain ⟨M, hM, hb⟩ := psiHat_decay hψ_smooth hψ1 hψ0 (k + 2)
  have hcont : Continuous (fun u : ℝ => ‖psiHat ψ u‖ * (1 + |u|) ^ k) :=
    (psiHat_continuous hψ_smooth hψ1 hψ0).norm.mul ((continuous_const.add continuous_abs).pow k)
  refine (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖psiHat ψ u‖ * (1 + |u|) ^ k ≤ M / (1 + |u|) ^ 2 := by
    calc ‖psiHat ψ u‖ * (1 + |u|) ^ k
        ≤ (M / (1 + |u|) ^ (k + 2)) * (1 + |u|) ^ k :=
          mul_le_mul_of_nonneg_right (hb u) (by positivity)
      _ = M / (1 + |u|) ^ 2 := by
          rw [pow_add]
          have hne : (1 + |u|) ≠ 0 := by positivity
          field_simp [hne]
  have h2 : (1 : ℝ) / (1 + |u|) ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    have : (1 + |u|) ^ 2 = 1 + 2 * |u| + u ^ 2 := by
      have : |u| ^ 2 = u ^ 2 := sq_abs u
      nlinarith
    linarith [abs_nonneg u]
  calc ‖psiHat ψ u‖ * (1 + |u|) ^ k
      ≤ M * (1 / (1 + |u|) ^ 2) := by linarith [show M * (1 / (1 + |u|) ^ 2) = M / (1 + |u|) ^ 2 by ring]
    _ ≤ M * (1 + u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 hM.le

lemma psiExt_fourier_inversion {ψ : ℝ → ℝ}
    (hψ_smooth : ∀ k : ℕ, ContDiff ℝ k ψ)
    (hψ1 : ∀ x : ℝ, 0 ≤ x → x ≤ 0.47 → ψ x = 1)
    (hψ0 : ∀ x : ℝ, 0.48 ≤ x → ψ x = 0) (t : ℝ) :
    (psiExt ψ t : ℂ) =
      ∫ u : ℝ, psiHat ψ u * Complex.exp (Complex.I * ((2 * Real.pi * t * u : ℝ) : ℂ)) := by
  let g : 𝓢(ℝ, ℂ) := psiSchwartz hψ_smooth hψ1 hψ0
  let fg : 𝓢(ℝ, ℂ) := 𝓕 g
  have hfg_int : Integrable (𝓕 (g : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe g]
    exact fg.integrable
  have hinv := congrFun (g.continuous.fourierInv_fourier_eq g.integrable hfg_int) t
  rw [Real.fourierInv_eq'] at hinv
  have hg_app : g t = (psiExt ψ t : ℂ) := rfl
  rw [hg_app] at hinv
  rw [← hinv]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  dsimp only
  have hf_eq : 𝓕 (g : ℝ → ℂ) u = psiHat ψ u := by
    rw [← SchwartzMap.fourier_coe g]
    exact psiHat_eq_fourier hψ_smooth hψ1 hψ0 u
  rw [hf_eq]
  have hi : inner ℝ u t = t * u := by simp [inner]
  rw [hi, smul_eq_mul, mul_comm]
  change psiHat ψ u * Complex.exp (↑(2 * Real.pi * (t * u)) * Complex.I) =
    psiHat ψ u * Complex.exp (Complex.I * ((2 * Real.pi * t * u : ℝ) : ℂ))
  congr 2
  push_cast
  ring

end
end Conjectures.TriangleLogSaving.Pv06
