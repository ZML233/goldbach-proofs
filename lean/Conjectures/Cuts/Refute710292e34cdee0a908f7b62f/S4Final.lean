import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Combine
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Mark
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Root
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace SM4

lemma center_sq {l K : ℕ} (hl : 2 ≤ l) (hk : 2 ≤ K) :
    Integrable (fun x => tailLog K l x 0 ^ 2) (μ K) ∧
    (∫ x, tailLog K l x 0 ^ 2 ∂μ K) ≤ 16 * distSq K (zetaPt l 0) := by
  have hc := fac_logGap_sq_sum_le (s := 1) (Nat.primesLE K) (by exact Subset.rfl)
    hk (by simp) (zetaPt_re_large hl 0)
  simp only [tailLog_zero_eq_sum hk hl,distSq]
  simpa only [norm_sub_rev (fac K _ 1)] using hc

lemma adjacent_sq {l K : ℕ} (hl : 2 ≤ l) (hk : 2 ≤ K) (j : ℤ) :
    Integrable (fun x => (tailLog K l x (j+1) - tailLog K l x j)^2) (μ K) ∧
    (∫ x, (tailLog K l x (j+1) - tailLog K l x j)^2 ∂μ K) ≤
      16 * ∑ p ∈ Nat.primesLE K \ band K l,
        ‖fac K p (zetaPt l j) - fac K p (zetaPt l (j+1))‖^2 := by
  simp only [tailLog_succ_sub_eq_sum hk hl]
  exact fac_logGap_sq_sum_le _ Finset.sdiff_subset hk
    (zetaPt_re_large hl j) (zetaPt_re_large hl (j+1))

lemma tail_log_done : TailLogEst := by
  intro δ hδ
  obtain ⟨C,c,hC,hc,hd⟩ := dist_done
  obtain ⟨B,hB,hadj⟩ := tailLog_adjacent_weight_le
  have ht := (tendsto_log_zetaPt_zero (C + 4*B) (by positivity)).eventually
    (ge_mem_nhds (show 0 < δ/32 by positivity))
  filter_upwards [eventually_ge_atTop 2,ht,eventually_zetaPt_zero_le c hc] with l hl hlim hz
  filter_upwards [eventually_ge_atTop 2,hd,hz] with K hk hdist hnorm
  have hn : 0 < N l := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hl' : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hmean := (center_sq hl hk).2.trans
    (mul_le_mul_of_nonneg_left (hdist _ (zetaPt_re_large hl 0) hnorm) (by norm_num))
  have hi (j : ℤ) : (∫ x, (tailLog K l x (j+1) - tailLog K l x j)^2 ∂μ K) ≤
      (16*B)/(N l:ℝ)^2 := by
    rw [mul_div_assoc]
    exact (adjacent_sq hl hk j).2.trans (mul_le_mul_of_nonneg_left
      (hadj l hl K hk j) (by norm_num))
  refine (measureReal_exists_abs_gt_Icc (μ K) (fun k x => tailLog K l x k)
    hn hl' (center_sq hl hk).1 hmean (fun j _ => (adjacent_sq hl hk j).1)
    (fun j _ => hi j)).trans ?_
  change (C + 4*B + 2 * Real.log (1 + ‖zetaPt l 0‖)) / (l:ℝ)^2 ≤ δ/32 at hlim
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (div_le_iff₀ (by positivity)).mp hlim
  linarith

theorem complete : ¬ SM4Check.Original := by
  have hshort := ngshort_of_scalar ngscalar sampling_done kernels_done.1 product_done dist_done
  have hsample := sampleBessel_of_errors sample_discretization testEst_modes
    sampling_done kernels_done.1 product_done
  exact finish_sm4 kernels_done.2 (tailGoal_of_smallRatio (smallRatio_of_short hshort))
    (divergence_of_bessel rootCover (rootEst_of_bandEst band_done)
      (root_bessel_done tail_log_done) hsample)
end SM4
end
