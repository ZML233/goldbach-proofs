import Mathlib

namespace ClosureConvexpatchPriceEventuallyIncrementProof

private lemma tendsto_div_nat_add_two (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => c / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => c * ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds (c * 0)) :=
    tendsto_const_nhds.mul h1.inv_tendsto_atTop
  simpa only [mul_zero, div_eq_mul_inv] using h2

private lemma div_nat_add_two_pos {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < c / ((n : ℝ) + 2) := by
  have hd : 0 < (n : ℝ) + 2 := by positivity
  exact div_pos hc hd

private lemma div_nat_add_two_lt {c : ℝ} (hc : 0 < c) (n : ℕ) :
    c / ((n : ℝ) + 2) < c := by
  have hd : (1 : ℝ) < (n : ℝ) + 2 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact div_lt_self hc hd

end ClosureConvexpatchPriceEventuallyIncrementProof

open ClosureConvexpatchPriceEventuallyIncrementProof in
theorem Conjectures.Bsd.ClosureConvexpatchPriceEventuallyIncrement : (by classical exact ∀ {f : ℝ → ℝ} {W : ℝ}, ConvexOn ℝ (Set.Icc 0 1) f → ContinuousOn f (Set.Icc 0 1) → f 0 = 0 → Filter.Tendsto (fun h => f h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds W) → (∀ t ∈ Set.Ioo 0 1, ∀ ε > 0, ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (f (t + h) - f t) / h ≤ W + ε) → f 1 = W) := by
  intro f W hf_conv hf_cont hf0 htend hinc
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hW_le : W ≤ f 1 := by
    let v : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    have hv_nhds : Filter.Tendsto v Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_nat_add_two 1,
        Filter.Eventually.of_forall fun n => div_nat_add_two_pos zero_lt_one n⟩
    have hv_ratio : Filter.Tendsto (fun n : ℕ => f (v n) / v n) Filter.atTop (nhds W) :=
      htend.comp hv_nhds
    refine le_of_tendsto' hv_ratio fun n => ?_
    have hv_pos : 0 < v n := div_nat_add_two_pos zero_lt_one n
    have hv_lt : v n < 1 := div_nat_add_two_lt zero_lt_one n
    have hcomb := hf_conv.2 h0_mem h1_mem (by linarith : 0 ≤ 1 - v n) hv_pos.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hf0] at hcomb
    exact (div_le_iff₀ hv_pos).mpr (by linarith)
  have hft_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t ≤ W * t := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt : t < 1 := ht.2
    suffices hdiv : f t / t ≤ W from (div_le_iff₀ ht_pos).mp hdiv
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let w : ℕ → ℝ := fun n => (1 - t) / ((n : ℝ) + 2)
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
    have hw_nhds : Filter.Tendsto w Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_nat_add_two (1 - t),
        Filter.Eventually.of_forall fun n => div_nat_add_two_pos h1t n⟩
    rcases (hw_nhds.eventually (hinc t ht ε hε)).exists with ⟨n, hn_le⟩
    have hw_pos : 0 < w n := div_nat_add_two_pos h1t n
    have hw_lt : w n < 1 - t := div_nat_add_two_lt h1t n
    have hth_pos : 0 < t + w n := by linarith
    have hth_mem : t + w n ∈ Set.Icc (0 : ℝ) 1 := ⟨hth_pos.le, by linarith⟩
    have ha_nonneg : 0 ≤ w n / (t + w n) := div_nonneg hw_pos.le hth_pos.le
    have hb_nonneg : 0 ≤ t / (t + w n) := div_nonneg ht_pos.le hth_pos.le
    have hab_sum : w n / (t + w n) + t / (t + w n) = 1 := by
      rw [← add_div, add_comm, div_self hth_pos.ne']
    have hcomb := hf_conv.2 h0_mem hth_mem ha_nonneg hb_nonneg hab_sum
    have hpt : (w n / (t + w n)) • (0 : ℝ) + (t / (t + w n)) • (t + w n) = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ t hth_pos.ne'
    rw [hpt] at hcomb
    simp only [smul_eq_mul, hf0, mul_zero, zero_add] at hcomb
    have hmul : f t * (t + w n) ≤ t * f (t + w n) := by
      have h1 := mul_le_mul_of_nonneg_right hcomb hth_pos.le
      have hrhs : t / (t + w n) * f (t + w n) * (t + w n) = t * f (t + w n) := by
        have hne : t + w n ≠ 0 := hth_pos.ne'
        field_simp
      rwa [hrhs] at h1
    have hsec : f t / t ≤ (f (t + w n) - f t) / w n := by
      rw [div_le_div_iff₀ ht_pos hw_pos]
      linarith
    exact hsec.trans hn_le
  have hf1_le : f 1 ≤ W := by
    let u : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hu_Ioo : ∀ n : ℕ, u n ∈ Set.Ioo (0 : ℝ) 1 := by
      intro n
      have hpos : 0 < 1 / ((n : ℝ) + 2) := div_nat_add_two_pos zero_lt_one n
      have hlt : 1 / ((n : ℝ) + 2) < 1 := div_nat_add_two_lt zero_lt_one n
      exact ⟨by linarith, by linarith⟩
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_div_nat_add_two 1)
    have hu_nhds : Filter.Tendsto u Filter.atTop (nhdsWithin 1 (Set.Icc 0 1)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_tend,
        Filter.Eventually.of_forall fun n => ⟨(hu_Ioo n).1.le, (hu_Ioo n).2.le⟩⟩
    have hfu_tend : Filter.Tendsto (fun n : ℕ => f (u n)) Filter.atTop (nhds (f 1)) :=
      (hf_cont 1 h1_mem).tendsto.comp hu_nhds
    have hWu_tend : Filter.Tendsto (fun n : ℕ => W * u n) Filter.atTop (nhds (W * 1)) :=
      tendsto_const_nhds.mul hu_tend
    have hle := le_of_tendsto_of_tendsto' hfu_tend hWu_tend fun n => hft_le (u n) (hu_Ioo n)
    simpa only [mul_one] using hle
  exact le_antisymm hf1_le hW_le
