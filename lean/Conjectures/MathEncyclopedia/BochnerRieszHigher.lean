import Mathlib
import Conjectures.MathEncyclopedia.BochnerRieszHigher.Part109

noncomputable section BochnerRieszHigherBridge

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem bochnerRiesz_cycles_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), FourierTransform.fourier f ξ *
      (if ‖ξ‖ < 1 then (((1 - ‖ξ‖ ^ 2) ^ δ : ℝ) : ℂ) else 0) *
      Complex.exp (2 * Real.pi * Complex.I * inner ℝ x ξ)) =
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ (2 * Real.pi) f x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [congrFun (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz_eq_fourierInv δ (2 * Real.pi) f) x,
    Real.fourierInv_eq']
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    have hfour : FourierTransform.fourier f ξ = FourierTransform.fourier (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ :=
      congrFun (SchwartzMap.fourier_coe f) ξ
    have hnorm : ‖(2 * Real.pi) • ξ‖ / (2 * Real.pi) = ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2pi, mul_div_cancel_left₀ _ h2pi.ne']
    have hsym : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszCyclesSymbol δ (2 * Real.pi) ξ =
        (if ‖ξ‖ < 1 then (((1 - ‖ξ‖ ^ 2) ^ δ : ℝ) : ℂ) else 0) := by
      unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszCyclesSymbol
        OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol
      rw [hnorm]
      split_ifs with hlt
      · have hpos : 0 ≤ 1 - ‖ξ‖ ^ 2 := by
          have hsq : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
          linarith
        rw [max_eq_left hpos]
      · have hnonpos : 1 - ‖ξ‖ ^ 2 ≤ 0 := by
          have hge : 1 ≤ ‖ξ‖ := le_of_not_gt hlt
          have hsq : 1 ≤ ‖ξ‖ ^ 2 := by nlinarith
          linarith
        rw [max_eq_right hnonpos, Real.zero_rpow hδ.ne', Complex.ofReal_zero]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * inner ℝ x ξ) =
        Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) := by
      rw [real_inner_comm x ξ]
      congr 1
      push_cast
      ring
    dsimp only
    rw [hfour, hsym, hexp, smul_eq_mul]
    ring

end BochnerRieszHigherBridge

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem Conjectures.MathEncyclopedia.BochnerRieszHigher : (by
  classical
  exact
    ∀ n : ℕ, 4 ≤ n →
    let E := EuclideanSpace ℝ (Fin n)
    ∀ (δ : ℝ) (p : NNReal), 1 < p →
      max ((n:ℝ)*|1/2-1/(p:ℝ)|-1/2) 0 < δ →
      let B := fun (f : SchwartzMap E ℂ) (x : E) =>
        ∫ ξ : E, FourierTransform.fourier f ξ *
          (if ‖ξ‖ < 1 then (((1-‖ξ‖^2)^δ : ℝ) : ℂ) else 0) *
          Complex.exp (2 * Real.pi * Complex.I * inner ℝ x ξ)
      ∃ C : NNReal, 0 < C ∧ ∀ f : SchwartzMap E ℂ,
        MeasureTheory.eLpNorm (B f) p ≤ C * MeasureTheory.eLpNorm (fun x => f x) p) := by
  classical
  intro n hn E δ p hp hδ B
  have hn2 : 2 ≤ n := by omega
  have hp1 : (1 : ENNReal) < (p : ENNReal) := by exact_mod_cast hp
  have hpt : (p : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hδ0 : 0 < δ := lt_of_le_of_lt (le_max_right _ _) hδ
  have hidx : OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex n (p : ENNReal) < δ := by
    unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszIndex
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal, ← one_div, abs_sub_comm]
    exact hδ
  obtain ⟨C₀, hC₀, hBR⟩ :=
    OAI.Analysis.Fourier.BochnerRiesz.localSmoothing_bochnerRiesz_strict_finite
      OAI.Analysis.Fourier.LocalSmoothing.euclidean_local_smoothing hn2 hp1 hpt hidx
  refine ⟨⟨C₀, hC₀.le⟩, by exact_mod_cast hC₀, ?_⟩
  intro f
  have hB : B f = OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ (2 * Real.pi) f := by
    funext x
    exact bochnerRiesz_cycles_eq hδ0 f x
  rw [hB]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbound := (hBR (2 * Real.pi) h2pi f).2
  rwa [ENNReal.ofReal_eq_coe_nnreal hC₀.le] at hbound
