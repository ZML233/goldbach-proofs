import QuarterBlend
namespace QuarterFifth.Recovery
open Filter ExplicitRoughFifth GoldbachRoughFifth
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem gamma_bound : 0.5602 < Real.exp (-Real.eulerMascheroniConstant) := by
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  have hh : (harmonic 256 : ℝ) < 6.1244 := by norm_num
  rw [Real.eulerMascheroniSeq', ite_eq_right (by decide : (256:ℕ) ≠ 0)] at hg
  have hl : Real.log ((256 : ℕ) : ℝ) = 8 * Real.log 2 := by
    rw [show ((256 : ℕ) : ℝ) = 2^8 by norm_num,Real.log_pow]; norm_num
  have hu : Real.eulerMascheroniConstant < 0.5793 := by
    linarith only [hg,hh,hl,Real.log_two_gt_d9]
  have h := Real.sum_range_le_log_div (x := (2199/7801 : ℝ)) (by norm_num) (by norm_num) 5
  rw [show (1 + (2199/7801 : ℝ))/(1-2199/7801) = (0.5602:ℝ)⁻¹ by norm_num,
      Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mp
  linarith only [hu,h]

theorem conditional_mass :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      Accurate (QuarterFifth.centralSieve N he) N (levelFor exponent N) (sieveDensity N) →
      2.60 * theta N ≤ Signed.mass N := by
  filter_upwards [clean_blend 0.0005 (by norm_num)] with N h he ha
  have hn : 0 ≤ theta N := by
    have := twinConstant_pos
    have hD : 0 < divisorCorrection N := lt_of_lt_of_le zero_lt_one (one_le_divisorCorrection N)
    unfold theta model
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hn) (h he ha)
  unfold blend
  linarith only [gamma_bound,coefficient]

theorem conditional_pairs :
    ∀ᶠ N : ℕ in atTop, ∀ he : Even N,
      Accurate (QuarterFifth.centralSieve N he) N (levelFor exponent N) (sieveDensity N) →
      Signed.moment N ≤ 1.80 * Signed.mass N → Signed.bias N ≤ 0.04 * theta N →
      0.90 * theta N ≤ ((QuarterFifth.pairs N).card : ℝ) := by
  filter_upwards [conditional_mass] with N h he ha
  exact Signed.target N (h he ha)
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.conditional_pairs
