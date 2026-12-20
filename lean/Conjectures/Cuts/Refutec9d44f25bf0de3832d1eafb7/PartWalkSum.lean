import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxCounting

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem intervalCardBound {Y m : ℕ} (hy : 4 ≤ Y) (hm : m ≤ Y^1599) :
    (Ioc m (4*m)).card ≤ Y^1600 := by
  rw [Nat.card_Ioc]
  calc
    4*m - m ≤ 4*m := Nat.sub_le _ _
    _ ≤ Y * Y^1599 := Nat.mul_le_mul hy hm
    _ = Y^1600 := by rw [← pow_succ']

private theorem diagonalSumBound {Y A B P Q : ℕ} (s : Scale Y A B P Q) :
    (∑ t ∈ parSet A B, if t.1 = t.2.2.2.2 then Y^4800 else 0) ≤ Y^11200 := by
  have hy : 4 ≤ Y := le_trans (by decide : 4 ≤ 10^10) s.big
  have hypos : 0 < Y := lt_of_lt_of_le (by decide : 0 < 4) hy
  have ha : (smallA A).card ≤ Y^1600 :=
    intervalCardBound hy (s.ah.trans (Nat.pow_le_pow_right hypos (by decide : 1597 ≤ 1599)))
  have hb : (pr B).card ≤ Y^1600 :=
    (card_filter_le _ _).trans (intervalCardBound hy s.bh)
  calc
    _ = (pr B).card * ((smallA A).card * ((smallA A).card * ((pr B).card * Y^4800))) := by
      simp only [parSet, sum_product]
      rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro b hmem
      simp only [sum_ite_eq, hmem, ↓reduceIte, sum_const, smul_eq_mul]
    _ ≤ Y^1600 * (Y^1600 * (Y^1600 * (Y^1600 * Y^4800))) :=
      Nat.mul_le_mul hb (Nat.mul_le_mul ha (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ hb)))
    _ = Y^11200 := by simp only [← pow_add]

theorem walkSum (hr : repeatedGoal) (hd : divisorLimitGoal) (hf : factorTotalGoal)
 (ht : ∀ {Y A B P Q : ℕ}, Scale Y A B P Q → (regulars (edges A B P Q)).card ≤ ∑ t ∈ parSet A B, caps Y A B t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
 (hhb : ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A) (hf : f ∈ pr B) (hh : h ∈ pr B)
(dvlim : ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y), caps Y A B b c e f h ≤ Y^3216 * factor c e f h + (if b = h then Y^4800 else 0)) :
 ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q → (walks (edges A B P Q)).card ≤ Y^11230 := by
  unfold divisorLimitGoal at hd
  filter_upwards [hd] with Y dvlim
  intro A B P Q s
  have hy : 3 ≤ Y := le_trans (by decide : 3 ≤ 10^10) s.big
  have hypos : 0 < Y := lt_of_lt_of_le (by decide : 0 < 3) hy
  have hreg : (regulars (edges A B P Q)).card ≤ Y^11219 + Y^11200 := by
    refine (ht s).trans ?_
    calc
      _ ≤ ∑ t ∈ parSet A B, (Y^3216 * factor t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 +
            (if t.1 = t.2.2.2.2 then Y^4800 else 0)) := by
        apply sum_le_sum
        intro t hmem
        simp only [parSet, mem_product] at hmem
        obtain ⟨hb, hc, he, hf', hh⟩ := hmem
        exact hhb s hb hc he hf' hh dvlim
      _ ≤ Y^3216 * Y^8003 + Y^11200 := by
        rw [sum_add_distrib, ← mul_sum]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (hf s dvlim)) (diagonalSumBound s)
      _ = Y^11219 + Y^11200 := by rw [← pow_add]
  calc
    _ ≤ (Y^11219 + Y^11200) + Y^11210 := (hr s).trans (Nat.add_le_add_right hreg _)
    _ ≤ (Y^11219 + Y^11219) + Y^11219 :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_right hypos (by decide)) _)
        (Nat.pow_le_pow_right hypos (by decide))
    _ = 3 * Y^11219 := by rw [← two_mul, ← Nat.succ_mul]
    _ ≤ Y * Y^11219 := Nat.mul_le_mul_right _ hy
    _ = Y^11220 := by rw [← pow_succ']
    _ ≤ Y^11230 := Nat.pow_le_pow_right hypos (by decide)

end Mx
