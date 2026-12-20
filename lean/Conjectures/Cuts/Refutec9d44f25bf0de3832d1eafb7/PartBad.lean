import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem majorRemainder {N K R d r : ℕ} {c : ℤ}
    (hN : 0 < N) (hK : 0 < K) (hprod : N = K * R)
    (h : |d * freq N r - c| ≤ 1 / (K : ℝ)) :
    |(d : ℤ) * r - c * N| ≤ (R : ℤ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have bound : |(d : ℝ) * r - c * N| ≤ (R : ℝ) := by
    calc
      _ = |((d : ℝ) * freq N r - c) * N| := by
        rw [sub_mul, freq, mul_assoc, div_mul_cancel₀ _ hn.ne']
      _ = |(d : ℝ) * freq N r - c| * N := by rw [abs_mul, abs_of_pos hn]
      _ ≤ 1 / (K : ℝ) * N := mul_le_mul_of_nonneg_right h hn.le
      _ = (R : ℝ) := by
        rw [hprod, Nat.cast_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hk.ne', one_mul]
  exact_mod_cast bound

private theorem majorNumerator {N R d r : ℕ} {c : ℤ}
    (hr : r < N) (hR : R < N) (h : |(d : ℤ) * r - c * N| ≤ (R : ℤ)) :
    0 ≤ c ∧ c ≤ (d : ℤ) := by
  have hn : 0 ≤ (N : ℤ) := Int.natCast_nonneg _
  have hsmall : (R : ℤ) < N := by exact_mod_cast hR
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor
  · by_contra hc
    have hneg := mul_le_mul_of_nonneg_right (show c ≤ -1 by omega) hn
    rw [neg_one_mul] at hneg
    have hp : 0 ≤ (d : ℤ) * r := by positivity
    omega
  · by_contra hc
    have hbig := mul_le_mul_of_nonneg_right (show (d : ℤ) + 1 ≤ c by omega) hn
    rw [add_mul, one_mul] at hbig
    have hd : (d : ℤ) * r ≤ (d : ℤ) * N := by
      exact_mod_cast Nat.mul_le_mul_left d hr.le
    omega

private def majorIndex (D R : ℕ) :=
  range (D + 1) ×ˢ (Icc (0 : ℤ) D ×ˢ Icc (-(R : ℤ)) R)

private def recoverMajor (N : ℕ) (i : ℕ × ℤ × ℤ) : ℕ :=
  (i.2.1 * N + i.2.2).toNat / i.1

private theorem majorIndex_card (D R : ℕ) :
    (majorIndex D R).card = (D + 1) * ((D + 1) * (2 * R + 1)) := by
  rw [majorIndex, card_product, card_range, card_product, Int.card_Icc, Int.card_Icc]
  congr 1
  congr 1
  omega

private theorem majorIndex_mem {N D R d r : ℕ} {c : ℤ}
    (hr : r < N) (hR : R < N) (hd : 0 < d) (hdD : d ≤ D)
    (h : |(d : ℤ) * r - c * N| ≤ (R : ℤ)) :
    r ∈ (majorIndex D R).image (recoverMajor N) := by
  obtain ⟨hc, hcd⟩ := majorNumerator hr hR h
  refine mem_image.mpr ⟨(d, c, (d : ℤ) * r - c * N), ?_, ?_⟩
  · refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hdD), ?_⟩
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨hc, hcd.trans ?_⟩, mem_Icc.mpr (abs_le.mp h)⟩
    exact_mod_cast hdD
  · change ((c * N + ((d : ℤ) * r - c * N)).toNat / d) = r
    rw [add_comm, sub_add_cancel, ← Nat.cast_mul, Int.toNat_natCast, Nat.mul_div_cancel_left _ hd]

private theorem majorCountBound {Y : ℕ} (hy : 3 ≤ Y) :
    (majorIndex (Y^226) (Y^454)).card ≤ Y^910 := by
  have hY : 0 < Y := by omega
  have hD : Y^226 + 1 ≤ Y^227 := by
    have hp : 0 < Y^226 := pow_pos hY _
    rw [pow_succ Y 226]
    exact le_trans (by omega) (Nat.mul_le_mul_left (Y^226) hy)
  have hR : 2 * Y^454 + 1 ≤ Y^455 := by
    have hp : 0 < Y^454 := pow_pos hY _
    rw [pow_succ Y 454]
    exact le_trans (by omega) (Nat.mul_le_mul_left (Y^454) hy)
  rw [majorIndex_card]
  calc
    _ ≤ Y^227 * (Y^227 * Y^455) := Nat.mul_le_mul hD (Nat.mul_le_mul hD hR)
    _ = Y^909 := by rw [← pow_add, ← pow_add]
    _ ≤ Y^910 := pow_le_pow_right₀ hY (by decide)

theorem majorCard {Y : ℕ} (hy : 10^10 ≤ Y) :
    ((range (Y^4801)).filter fun r => major Y (freq (Y^4801) r)).card ≤ Y^910 := by
  have hY : 3 ≤ Y := by omega
  have hpos : 0 < Y := by omega
  have hR : Y^454 < Y^4801 := pow_lt_pow_right₀ (by omega : 1 < Y) (by decide)
  refine le_trans (card_le_card ?_)
    (card_image_le.trans (majorCountBound hY) :
      ((majorIndex (Y^226) (Y^454)).image (recoverMajor (Y^4801))).card ≤ Y^910)
  intro r hr
  obtain ⟨hrN, d, hd, hdD, c, hc⟩ := mem_filter.mp hr
  rw [← Nat.cast_pow] at hc
  have hprod : Y^4801 = Y^4347 * Y^454 := by rw [← pow_add]
  exact majorIndex_mem (mem_range.mp hrN) hR hd hdD
    (majorRemainder (pow_pos hpos _) (pow_pos hpos _) hprod hc)

end Mx
