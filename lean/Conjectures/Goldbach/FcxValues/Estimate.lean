import Conjectures.Goldbach.FcxValues.Dominant

/-
Adapted from Conjectures.Goldbach.FcxSquareSum.Estimate.
-/

/-
SPDX-License-Identifier: Apache-2.0
Absolute bounds, including the improvements at primes two and three.
-/

noncomputable section
namespace SumGrid
open Real OrderTriple OAI.NumberTheory.Beal

variable {x y z p : ℕ}

def ceiling (z : ℕ) : ℝ :=
  82070 + (if 3 ∣ z then 28392 else 75000)*log 3 -
  (if 2 ∣ z then 17664 else 0)*log 2

def Tight (p z : ℕ) : Prop := (4639*(p:ℝ)-37518)*log z < ceiling z

theorem estimate (he : y^3+z^p=x^2) (hle : y^3 ≤ z^p) (hp : 11 ≤ p)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z) :
    Tight p z := by
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hz' : 0 < z := by omega
  let X : ℤ := ↑(x^2:ℕ)
  let Z : ℤ := ↑(z^p:ℕ)
  have hs : Signed (y^3) (z^p) (x^2) X Z := by
    refine ⟨⟨pow_pos hy' _,pow_pos hz' _,pow_pos hx' _,
      (hyz.pow_left _).pow_right _,(hxz.symm.pow_left _).pow_right _,
      (hxy.symm.pow_left _).pow_right _,by omega⟩,?_,?_,?_⟩
    · unfold X; omega
    · unfold Z; omega
    unfold X Z; omega
  have hn : ¬ IsSquare (-3*X*Z) := by
    rintro ⟨v,hv⟩
    have hneg : -3 * X * Z < 0 := by
      unfold X Z
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by decide) (by positivity)) (by positivity)
    exact (not_lt_of_ge (mul_self_nonneg v)) (hv ▸ hneg)
  have hl : Carrier (z^p) z := ⟨hz',fun _ hq hd => hq.dvd_of_dvd_pow hd⟩
  have hh := signature_dominant hs hn he hle (Full.pow hy' 3)
    ((Full.pow hz' p).mono hp) (Full.pow hx' 2) hl
  have h₂ : 2 ∣ z^p ↔ 2 ∣ z :=
    ⟨Nat.prime_two.dvd_of_dvd_pow,fun h => dvd_pow h (by omega)⟩
  have h₃ : 3 ∣ z^p ↔ 3 ∣ z :=
    ⟨Nat.prime_three.dvd_of_dvd_pow,fun h => dvd_pow h (by omega)⟩
  rw [Nat.cast_pow,log_pow,dyadicBonus,triadicCost] at hh
  simp only [h₂,h₃] at hh
  unfold Tight ceiling
  split_ifs at hh ⊢ <;> linarith only [hh]

theorem Tight.general (h : Tight p z) : inRange true p z := by
  refine h.trans_le ?_
  unfold ceiling limitIso
  simp only [ite_true]
  linarith only [log_two_gt_d9]

lemma lower (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) : 13511 * log z < ceiling z := by
  have ha : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hb : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  unfold Tight at h
  linarith only [h,mul_le_mul_of_nonneg_right ha hb]

private lemma log_edge_193445 : 12172748511/1000000000 ≤ log 193445 := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one, div_one] using
    (enclose 193445 1 12172748511 12172748516 (by decide) (by decide +kernel)).1

lemma edge (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) :
    z ≤ 193444 := by
  by_contra! hn
  have ht' : log 193445 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 193445 ≤ z from hn))
  have hu := lower hp hz h
  unfold ceiling at hu
  split_ifs at hu <;> linarith only [ht',hu,log_edge_193445,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

private lemma log_edge_78163 : 11266551666/1000000000 ≤ log 78163 := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one, div_one] using
    (enclose 78163 1 11266551666 11266551671 (by decide) (by decide +kernel)).1

lemma edge_even (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) (he : 2 ∣ z) :
    z ≤ 78162 := by
  by_contra! hn
  have ht' : log 78163 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 78163 ≤ z from hn))
  have hu := lower hp hz h
  unfold ceiling at hu
  simp only [he,↓reduceIte] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_edge_78163,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

private lemma log_edge_4373 : 8383204549/1000000000 ≤ log 4373 := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one, div_one] using
    (enclose 4373 1 8383204549 8383204554 (by decide) (by decide +kernel)).1

lemma edge_three (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) (ht : 3 ∣ z) :
    z ≤ 4372 := by
  by_contra! hn
  have ht' : log 4373 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 4373 ≤ z from hn))
  have hu := lower hp hz h
  unfold ceiling at hu
  simp only [ht,↓reduceIte] at hu
  split_ifs at hu <;> linarith only [ht',hu,log_edge_4373,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

private lemma log_edge_1768 : 7477604241/1000000000 ≤ log 1768 := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat, Int.cast_one, Nat.cast_one, div_one] using
    (enclose 1768 1 7477604241 7477604246 (by decide) (by decide +kernel)).1

lemma edge_even_three (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) (he : 2 ∣ z) (ht : 3 ∣ z) :
    z ≤ 1767 := by
  by_contra! hn
  have ht' : log 1768 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 1768 ≤ z from hn))
  have hu := lower hp hz h
  unfold ceiling at hu
  simp only [he,↓reduceIte] at hu
  simp only [ht,↓reduceIte] at hu
  linarith only [ht',hu,log_edge_1768,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9]

end SumGrid
end
