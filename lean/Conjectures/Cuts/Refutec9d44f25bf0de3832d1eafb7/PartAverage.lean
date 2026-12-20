import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxCorr

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem prOdd {H r : ℕ} (hH : 2 ≤ H) (hr : r ∈ pr H) : Odd r := by
  obtain ⟨hi, hp⟩ := mem_filter.mp hr
  exact hp.odd_of_ne_two (ne_of_gt (hH.trans_lt (mem_Ioc.mp hi).1))

private theorem edgeSum (Y A B P Q : ℕ) (hB : 2 ≤ B) (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    (∑ e ∈ edges A B P Q, weight Y e * w e) =
      ∑ b ∈ pr B, ∑ p ∈ pr P, ∑ q ∈ pr Q, core Y A b p q := by
  unfold edges box
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  simp only [Finset.sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  unfold core aa
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have he : Even (a * p + b * q) ↔ Odd a := by
    simp only [Nat.even_add, Nat.even_mul, Nat.not_even_iff_odd.mpr (prOdd hB hb),
      Nat.not_even_iff_odd.mpr (prOdd hP hp), Nat.not_even_iff_odd.mpr (prOdd hQ hq),
      or_false, iff_false, Nat.not_even_iff_odd]
  simp only [total, weight, he]

private theorem sumBound {ι : Type} (t : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ t, f i ≤ c) : (∑ i ∈ t, f i) ≤ (t.card : ℝ) * c := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

private theorem scaleLower {Y H m : ℕ} (hy : 1 ≤ Y) (hm : 1 ≤ m) (h : Y^m ≤ H) :
    Y ≤ H := by
  exact le_trans (by simpa only [pow_one] using Nat.pow_le_pow_right hy hm) h

private theorem scaleUpper {Y H m : ℕ} (hy : 1 ≤ Y) (hm : m ≤ 4800) (h : H ≤ Y^m) :
    H ≤ Y^4800 := by
  exact le_trans h (pow_le_pow_right₀ hy hm)

private theorem smallError {Y A : ℕ} (hy : 160 ≤ Y) (ha : Y^1596 ≤ A) :
    2 * (Y:ℝ)^300 * 10 ≤ (A:ℝ) / (8 * (Y:ℝ)^300) := by
  have hy' : (160:ℝ) ≤ Y := by exact_mod_cast hy
  have hy1 : (1:ℝ) ≤ Y := le_trans (by norm_num) hy'
  have hy0 : (0:ℝ) < Y := zero_lt_one.trans_le hy1
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 160 * (Y:ℝ)^600 := by ring
    _ ≤ (Y:ℝ) * (Y:ℝ)^600 := mul_le_mul_of_nonneg_right hy' (by positivity)
    _ = (Y:ℝ)^601 := (pow_succ' _ 600).symm
    _ ≤ (Y:ℝ)^1596 := pow_le_pow_right₀ hy1 (by decide)
    _ ≤ A := by exact_mod_cast ha

private theorem rowBound {Y A d : ℕ} (hy : 160 ≤ Y) (ha : Y^1596 ≤ A)
    (hd : d ∈ primesD Y) (f : ℕ → ℝ)
    (hdiag : f d ≤ -(A:ℝ) / (4 * (Y:ℝ)^300))
    (hoff : ∀ k ∈ kg Y, k ≠ d → f k ≤ 10) :
    (∑ k ∈ kg Y, f k) ≤ -((A:ℝ) / (8 * (Y:ℝ)^300)) := by
  have hd' : d ∈ kg Y := by
    obtain ⟨hi, hp⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨hp.pos, (mem_Ioc.mp hi).2.trans (Nat.le_mul_of_pos_left _ (by decide))⟩
  have hc : ((kg Y).erase d).card ≤ 2 * Y^300 := by
    apply card_erase_le.trans
    rw [kg, Nat.card_Icc]
    omega
  have hrest : (∑ k ∈ (kg Y).erase d, f k) ≤ (A:ℝ) / (8 * (Y:ℝ)^300) := by
    calc
      _ ≤ (((kg Y).erase d).card : ℝ) * 10 := by
        apply sumBound
        intro k hk
        exact hoff k (mem_erase.mp hk).2 (mem_erase.mp hk).1
      _ ≤ 2 * (Y:ℝ)^300 * 10 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact_mod_cast hc
      _ ≤ _ := smallError hy ha
  rw [← sum_erase_add _ _ hd']
  refine (add_le_add hrest hdiag).trans_eq ?_
  ring

private theorem productBound {Y A B P Q D b p q : ℕ} (s : Scale Y A B P Q)
    (hy : (1:ℝ) ≤ Y)
    (hD : (Y:ℝ)^300 ≤ 10^8 * logN Y * D)
    (hB : (B:ℝ) ≤ 10^8 * logN Y * b)
    (hP : (P:ℝ) ≤ 10^8 * logN Y * p)
    (hQ : (Q:ℝ) ≤ 10^8 * logN Y * q) :
    (Y:ℝ)^9600 ≤ 10^35 * (logN Y)^4 *
      ((b:ℝ) * (p * (q * (D * ((A:ℝ) / (8 * (Y:ℝ)^300)))))) := by
  have hlog : 0 ≤ logN Y := Real.log_nonneg hy
  have hpos : (0:ℝ) < Y := zero_lt_one.trans_le hy
  have hap : (A:ℝ) * P = (Y:ℝ)^4800 := by exact_mod_cast s.ap
  have hbq : (B:ℝ) * Q = (Y:ℝ)^4800 := by exact_mod_cast s.bq
  calc
    (Y:ℝ)^9600 = ((A:ℝ) * P * (B * (Q:ℝ)) * (Y:ℝ)^300) / (Y:ℝ)^300 := by
      rw [mul_div_cancel_right₀ _ (by positivity), hap, hbq, ← pow_add]
    _ ≤ ((A:ℝ) * (10^8 * logN Y * p) * ((10^8 * logN Y * b) * (10^8 * logN Y * q))
          * (10^8 * logN Y * D)) / (Y:ℝ)^300 := by gcongr
    _ = (8 * 10^32) * (logN Y)^4 *
        ((b:ℝ) * (p * (q * (D * ((A:ℝ) / (8 * (Y:ℝ)^300)))))) := by ring
    _ ≤ _ := by
      gcongr
      norm_num

theorem corr (hm : manyGoal)
 (hdg : ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b p q : ℕ} (hb : b ∈ pr B) (hp : p ∈ pr P) (hq : q ∈ pr Q) {d : ℕ} (hd : d ∈ primesD Y) , tr A b p q d d ≤ -(A:ℝ) / (4*Y^300))
 (hof : ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b p q : ℕ} (hb : b ∈ pr B) (hp : p ∈ pr P) (hq : q ∈ pr Q) {d : ℕ} (hd : d ∈ primesD Y) {k : ℕ} (hk : k ∈ kg Y) (hne : k ≠ d) , tr A b p q d k ≤ 10)
 (hex : ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b p q : ℕ} (hb : b ∈ pr B) (hp : p ∈ pr P) (hq : q ∈ pr Q) , core Y A b p q = ∑ d ∈ primesD Y, ∑ k ∈ kg Y, tr A b p q d k) :
 ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q →
 (Y:ℝ)^9600 ≤ 10^35 * (logN Y)^4 * |∑ e ∈ edges A B P Q, weight Y e * w e| := by
  unfold manyGoal at hm
  filter_upwards [hm] with Y hmany
  intro A B P Q s
  have hy : 160 ≤ Y := le_trans (by decide) s.big
  have hy2 : 2 ≤ Y := le_trans (by decide) hy
  have hy1 : 1 ≤ Y := le_trans (by decide) hy2
  have hb : Y ≤ B := scaleLower hy1 (by decide) s.bl
  have hp : Y ≤ P := scaleLower hy1 (by decide) s.pl
  have hq : Y ≤ Q := scaleLower hy1 (by decide) s.ql
  have hB := hmany.2 B hb (scaleUpper hy1 (by decide) s.bh)
  have hP := hmany.2 P hp (scaleUpper hy1 (by decide) s.ph)
  have hQ := hmany.2 Q hq (scaleUpper hy1 (by decide) s.qh)
  rw [edgeSum Y A B P Q (hy2.trans hb) (hy2.trans hp) (hy2.trans hq)]
  have hsum : (∑ b ∈ pr B, ∑ p ∈ pr P, ∑ q ∈ pr Q, core Y A b p q) ≤
      ((pr B).card:ℝ) * ((pr P).card * ((pr Q).card *
        ((primesD Y).card * -((A:ℝ) / (8 * (Y:ℝ)^300))))) := by
    refine sumBound _ _ _ fun b hb' => ?_
    refine sumBound _ _ _ fun p hp' => ?_
    refine sumBound _ _ _ fun q hq' => ?_
    rw [hex s hb' hp' hq']
    refine sumBound _ _ _ fun d hd => ?_
    exact rowBound hy s.al hd (tr A b p q d) (hdg s hb' hp' hq' hd)
      (fun k hk hne => hof s hb' hp' hq' hd hk hne)
  have hneg := (neg_le_neg hsum).trans (neg_le_abs _)
  simp only [mul_neg, neg_neg] at hneg
  apply (productBound s (by exact_mod_cast hy1) hmany.1 hB hP hQ).trans
  exact mul_le_mul_of_nonneg_left hneg (by positivity)

end Mx
