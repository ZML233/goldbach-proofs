import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Orig
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Defs

noncomputable section
open Finset MeasureTheory Filter V17
open SM4Check (centered window)
namespace SM4

private theorem centered_norm (K : ℕ) (x : X K) (u : ℝ) :
    ‖centered K x u‖ = centered K x u := by
  rw [Real.norm_eq_abs]
  apply abs_of_nonneg
  unfold centered SM4Check.speed
  split
  · exact le_rfl
  · exact abs_nonneg _

/-- Constant spatial means give the exact mean over the entire time window. -/
theorem centered_fubini {K : ℕ} (hk : 1000 ≤ K) {m : ℝ}
    (hs : ∀ u : ℝ, Integrable (fun x => centered K x u) (μ K) ∧
      (∫ x, centered K x u ∂μ K) = m)
    (hm : Measurable (Function.uncurry (centered K))) :
    (∀ᵐ x ∂μ K, IntegrableOn (centered K x) (window K)) ∧
    Integrable (fun x => ∫ u in window K, centered K x u) (μ K) ∧
    (∫ x, (∫ u in window K, centered K x u) ∂μ K) = m * SM4Check.len K := by
  have hn (u : ℝ) : (∫ x, ‖centered K x u‖ ∂μ K) = m := by
    simp only [centered_norm, (hs u).2]
  have hp : Integrable (Function.uncurry (centered K))
      ((μ K).prod (volume.restrict (window K))) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun u => (hs u).1), ?_⟩
    change IntegrableOn (fun u => ∫ x, ‖centered K x u‖ ∂μ K) (window K)
    simp only [hn]
    exact integrableOn_const (s := window K) (by unfold window; exact measure_Icc_lt_top.ne)
  refine ⟨hp.prod_right_ae, hp.integral_prod_left, ?_⟩
  have hl : volume.real (window K) = SM4Check.len K := by
    simp [Measure.real, window, Real.volume_Icc, (SM4Check.len_pos hk).le]
  rw [integral_integral_swap hp]
  simp only [show ∀ u : ℝ, (∫ x, centered K x u ∂μ K) = m from fun u => (hs u).2,
    setIntegral_const, hl, smul_eq_mul, mul_comm m]

variable
  (hshift : ∀ {K : ℕ}, 2 ≤ K → Integrable (speed K) (μ K) → ∀ u : ℝ,
    Integrable (fun x => centered K x u) (μ K) ∧
    (∫ x, centered K x u ∂μ K) = h K * (∫ x, speed K x ∂μ K))
  (hmeas : ∀ K : ℕ, Measurable (Function.uncurry (centered K)))

include hshift hmeas in
theorem mean_of_target (ht : target) : SM4Check.MeanInput := by
  intro δ hδ N
  obtain ⟨K, hK, hi, he⟩ := ht δ hδ (max N 1000)
  have hk : 1000 ≤ K := (le_max_right _ _).trans hK
  obtain ⟨ha, hb, hc⟩ := centered_fubini hk (hshift (K := K) (by omega) hi) (hmeas K)
  refine ⟨K, (le_max_left _ _).trans hK, ha, hb, ?_⟩
  have hh : 0 ≤ h K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  rw [mul_comm δ]
  exact hc.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hh)
    (SM4Check.len_pos hk).le)

include hshift hmeas in
theorem refute_of_target (ht : target) : ¬ SM4Check.Original :=
  SM4Check.refute_of_mean (mean_of_target hshift hmeas ht)

end SM4
end
