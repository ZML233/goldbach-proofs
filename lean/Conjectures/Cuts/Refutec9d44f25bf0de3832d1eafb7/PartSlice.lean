import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEnd
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem logFourthBound :
    ∀ᶠ Y : ℕ in atTop, (logN Y)^4 * 10^40 ≤ (Y : ℝ) := by
  have h := isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) (show (0 : ℝ) < 1 by exact one_pos)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (h.def (show (0 : ℝ) < 1 / 10^40 by positivity))] with Y hY
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg Y : 0 ≤ (Y : ℝ)), one_div, inv_mul_eq_div] at hY
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 10^40)).mp
  exact (le_abs_self _).trans hY

private theorem lightSize {Y l a b c : ℕ} (hY : 0 < Y)
    (h : l ^ 4 ≤ a * b * Y^3110 * c^2)
    (ha : a ≤ Y^11230) (hb : b ≤ Y^8005) (hc : c ≤ Y^8003) :
    l ≤ Y^9588 := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le l) (Nat.zero_le (Y^9588))
    (show (4 : ℕ) ≠ 0 by decide)).mp
  calc
    l ^ 4 ≤ a * b * Y^3110 * c^2 := h
    _ ≤ Y^11230 * Y^8005 * Y^3110 * (Y^8003)^2 := by gcongr
    _ = Y^38351 := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ (Y^9588)^4 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (show 1 ≤ Y from hY) (show 38351 ≤ 9588 * 4 by decide)

private theorem deviationBound {y d : ℝ} (hy : 1 ≤ y) (hd : d ≤ y^9500) :
    8 * y^3 * (y^3205 + 1) / y^3110 * d ≤ 16 * y^9598 := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  calc
    _ ≤ 8 * y^3 * (y^3205 + y^3205) / y^3110 * y^9500 := by
      apply le_trans (mul_le_mul_of_nonneg_left hd (by positivity))
      gcongr
      exact one_le_pow₀ hy
    _ = 16 * y^9598 := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity : y^3110 ≠ 0)]
      ring

private theorem absorbErrors {y L C S : ℝ} (hy : 1 ≤ y)
    (hlog : L^4 * 10^40 ≤ y) (hcov : y^9600 ≤ 10^35 * L^4 * C)
    (hgraph : C ≤ 30 * S + 10 * y^9591 + 16 * y^9598) :
    C ≤ 60 * S := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hpow : y^9591 ≤ y^9598 := pow_le_pow_right₀ hy (by decide)
  have hsmall : 10^35 * L^4 * (52 * y^9598) ≤ y^9600 := by
    calc
      _ = L^4 * (52 * 10^35) * y^9598 := by ring
      _ ≤ L^4 * 10^40 * y^9598 := by
        gcongr
        norm_num
      _ ≤ y * y^9598 := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = y^9599 := by rw [← pow_succ']
      _ ≤ y^9600 := pow_le_pow_right₀ hy (by decide)
  have hpos : 0 < 10^35 * L^4 := by
    refine lt_of_le_of_ne (by positivity) ?_
    intro h
    rw [← h, zero_mul] at hcov
    exact (not_lt_of_ge hcov) (by positivity)
  have hC : 52 * y^9598 ≤ C := le_of_mul_le_mul_left (hsmall.trans hcov) hpos
  linarith only [hgraph, hpow, hC]

theorem sliceLB (hs : sizeEdgesGoal) (hw : wBoundGoal) (hx : xBoundGoal) (hg : graphGoal) (hc : compressGoal) (hl : lightGoal) (hd : wdGoal) (hcor : covGoal) (hdev : devGoal) : sliceGoal := by
  unfold sliceGoal
  filter_upwards [hw, hd, hcor, logFourthBound, eventually_ge_atTop 1] with
    Y hwY hdY hcorY hlog hY
  intro A B P Q h u v
  have hy : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hy0 : 0 < (Y : ℝ) := lt_of_lt_of_le zero_lt_one hy
  have hY0 : 0 < Y := hY
  obtain ⟨hrow, hcol, he⟩ := hs h
  obtain ⟨l, hlight, hgraph⟩ := hg (edges A B P Q) u v (weight Y)
    ((Y : ℝ)^3) (Y^3110) (Y^3205) (by positivity) (by positivity)
    (fun e hmem => (he e hmem).1)
    (fun e hmem => hx h e (mem_filter.mp hmem).1)
    (hwY A B P Q h) hc hl
  have hlower := hcorY A B P Q h
  have hlSize : (l : ℝ) ≤ (Y : ℝ)^9588 := by
    exact_mod_cast lightSize hY0 hlight (hdY A B P Q h) hrow hcol
  have hlTerm : 10 * (Y : ℝ)^3 * l ≤ 10 * (Y : ℝ)^9591 := by
    calc
      _ ≤ 10 * (Y : ℝ)^3 * (Y : ℝ)^9588 := by gcongr
      _ = 10 * (Y : ℝ)^9591 := by rw [mul_assoc, ← pow_add]
  simp only [Nat.cast_pow] at hgraph
  have hcorr : |∑ e ∈ edges A B P Q, weight Y e * w e| ≤
      60 * ∑ e ∈ edges A B P Q, err u v e := by
    apply absorbErrors hy hlog hlower
    exact hgraph.trans (add_le_add (add_le_add le_rfl hlTerm) (deviationBound hy (hdev h)))
  have hsum : (logN Y)^2 * (∑ e ∈ edges A B P Q, err u v e) ≤ slice A B P Q u v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e hmem
    exact mul_le_mul_of_nonneg_right (he e hmem).2.2.2 (abs_nonneg _)
  have hsn : 0 ≤ slice A B P Q u v := by
    apply le_trans _ hsum
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ => abs_nonneg _)
  calc
    (Y : ℝ)^9600 ≤ _ := hlower
    _ ≤ 10^35 * (logN Y)^4 * (60 * ∑ e ∈ edges A B P Q, err u v e) :=
      mul_le_mul_of_nonneg_left hcorr (by positivity)
    _ = (60 * 10^35) * (logN Y)^2 *
        ((logN Y)^2 * ∑ e ∈ edges A B P Q, err u v e) := by ring
    _ ≤ 10^38 * (logN Y)^2 * slice A B P Q u v := by
      apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      gcongr
      norm_num

end Mx
