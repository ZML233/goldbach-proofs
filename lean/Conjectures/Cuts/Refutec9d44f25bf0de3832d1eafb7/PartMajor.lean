import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEstimates

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem majorDenominator {Y d r : ℕ} (hy : 20 ≤ Y)
    (hd : d ≤ Y ^ 226) (hr : r ∈ primesD Y) : d < r := by
  have hlow := (mem_Ioc.mp (mem_filter.mp hr).1).1
  refine lt_of_le_of_lt (hd.trans ?_) hlow
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
  calc
    Y ^ 226 * 20 ≤ Y ^ 226 * Y := Nat.mul_le_mul_left _ hy
    _ = Y ^ 227 := (pow_succ _ _).symm
    _ ≤ Y ^ 300 := Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 20) hy) (by decide)
    _ ≤ 9 * Y ^ 300 := Nat.le_mul_of_pos_left _ (by decide)

private theorem majorCardIoc {a b : ℕ} (f : ℕ → Prop) [DecidablePred f] :
    ((Ioc a b).filter f).card ≤ b := by
  apply (card_filter_le _ _).trans
  rw [Nat.card_Ioc]
  exact Nat.sub_le _ _

private theorem majorSum {Y m n k : ℕ} (hy : 1 ≤ (Y : ℝ)) (S : Finset ℕ)
    (hS : S.card ≤ Y ^ m) (f : ℕ → ℝ) (hf : ∀ i ∈ S, f i ≤ (Y : ℝ) ^ n)
    (hk : m + n ≤ k) : ∑ i ∈ S, f i ≤ (Y : ℝ) ^ k := by
  have hc : (S.card : ℝ) ≤ (Y : ℝ) ^ m := by exact_mod_cast hS
  calc
    ∑ i ∈ S, f i ≤ ∑ _i ∈ S, (Y : ℝ) ^ n := sum_le_sum hf
    _ = (S.card : ℝ) * (Y : ℝ) ^ n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Y : ℝ) ^ m * (Y : ℝ) ^ n := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (Y : ℝ) ^ (m + n) := (pow_add _ _ _).symm
    _ ≤ (Y : ℝ) ^ k := pow_le_pow_right₀ hy hk

private theorem majorError {Y A P p d : ℕ} {c : ℤ} {t : ℝ}
    (hy : 402 ≤ (Y : ℝ)) (hap : (A : ℝ) * P = (Y : ℝ) ^ 4800)
    (hp : (p : ℝ) ≤ 4 * P) (hd : (d : ℝ) ≤ (Y : ℝ) ^ 226)
    (ht : |d * t - c| ≤ 1 / (Y : ℝ) ^ 4347) :
    2 * (d : ℝ) + 100 * (A : ℝ) * |d * (p * t) - (↑((p : ℤ) * c) : ℝ)| ≤
      (Y : ℝ) ^ 454 := by
  have hy1 : 1 ≤ (Y : ℝ) := le_trans (by norm_num) hy
  have hy0 : 0 < (Y : ℝ) := zero_lt_one.trans_le hy1
  have herr : |d * (p * t) - (↑((p : ℤ) * c) : ℝ)| = (p : ℝ) * |d * t - c| := by
    rw [Int.cast_mul, Int.cast_natCast, mul_left_comm, ← mul_sub, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg p)]
  have he : 100 * (A : ℝ) * ((p : ℝ) * |d * t - c|) ≤ 400 * (Y : ℝ) ^ 453 := by
    calc
      _ ≤ 100 * (A : ℝ) * (4 * P * (1 / (Y : ℝ) ^ 4347)) := by gcongr
      _ = 400 * ((A : ℝ) * P / (Y : ℝ) ^ 4347) := by ring
      _ = 400 * (Y : ℝ) ^ 453 := by
        rw [hap, show (4800 : ℕ) = 453 + 4347 by decide, pow_add,
          mul_div_cancel_right₀ _ (pow_ne_zero _ hy0.ne')]
  rw [herr]
  calc
    _ ≤ 2 * (Y : ℝ) ^ 453 + 400 * (Y : ℝ) ^ 453 :=
      by
        have hsmall : (d : ℝ) ≤ (Y : ℝ) ^ 453 :=
          hd.trans (pow_le_pow_right₀ hy1 (by decide))
        linarith only [hsmall, he]
    _ = 402 * (Y : ℝ) ^ 453 := by rw [← add_mul]; norm_num
    _ ≤ (Y : ℝ) * (Y : ℝ) ^ 453 := mul_le_mul_of_nonneg_right hy (by positivity)
    _ = (Y : ℝ) ^ 454 := (pow_succ' _ _).symm

private theorem majorSeries (hp : periodicGoal) (ha : abelGoal)
    {Y A B P Q : ℕ} (s : Scale Y A B P Q) {t : ℝ} (hm : major Y t)
    {p : ℕ} (hmem : p ∈ pr P) :
    ‖series (Ioc A (4*A)) (x Y) (p*t)‖ ≤ (Y : ℝ) ^ 755 := by
  obtain ⟨d, hd, hdY, c, ht⟩ := hm
  have hy : 402 ≤ Y := le_trans (by decide) s.big
  have hy1 : 1 ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y from le_trans (by decide) hy)
  have hp4 := (mem_Ioc.mp (mem_filter.mp hmem).1).2
  have hcard : (primesD Y).card ≤ Y ^ 300 := majorCardIoc Nat.Prime
  have hsum : series (Ioc A (4*A)) (x Y) (p*t) =
      ∑ r ∈ primesD Y, series (Ioc A (4*A)) (atom r) (p*t) := by
    simp only [series, x, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  refine majorSum (n := 454) hy1 _ hcard _ ?_ (by decide)
  intro r hr
  have hdr := majorDenominator (le_trans (by decide : 20 ≤ 402) hy) hdY hr
  have hrp := (mem_filter.mp hr).2
  refine (ha A r d ((p : ℤ) * c) (p*t) hd
    (fun M _ => hp A M r d _ hrp hd hdr)).trans ?_
  exact majorError (P := P) (by exact_mod_cast hy) (by exact_mod_cast s.ap)
    (by exact_mod_cast hp4) (by exact_mod_cast hdY) ht

theorem majorArc (hp : periodicGoal) (ha : abelGoal) {Y A B P Q : ℕ} (s : Scale Y A B P Q) {t : ℝ} (hm : major Y t) :
 leftE Y A P t ≤ (Y:ℝ)^6185 ∧ ‖u Y A P t‖ ≤ (Y:ℝ)^4191 := by
  have hy : 4 ≤ Y := le_trans (by decide) s.big
  have hy1 : 1 ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y from le_trans (by decide) hy)
  have hcard : (pr P).card ≤ Y ^ 3205 := by
    calc
      (pr P).card ≤ 4 * P := majorCardIoc Nat.Prime
      _ ≤ Y * Y ^ 3204 := Nat.mul_le_mul hy s.ph
      _ = Y ^ 3205 := (pow_succ' _ _).symm
  constructor
  · unfold leftE spec
    refine majorSum (n := 1510) hy1 _ hcard _ ?_ (by decide)
    intro p hmem
    calc
      _ ≤ ((Y : ℝ) ^ 755) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (majorSeries hp ha s hm hmem) _
      _ = (Y : ℝ) ^ 1510 := (pow_mul _ 755 2).symm
  · unfold u full
    refine (norm_sum_le _ _).trans ?_
    exact majorSum (n := 755) hy1 _ hcard _ (fun _ hmem => majorSeries hp ha s hm hmem)
      (by decide)

end Mx

