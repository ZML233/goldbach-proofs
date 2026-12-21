import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.Defs

namespace Above
open EightSecondProof Finset
open scoped Classical

private lemma box_bound (n : ℕ) (m : Multiset ℕ) {l r : ℝ} (hl : 0 < l) (hr : r < 1/2) :
    |Zc n (Set.Ico l r) m| ≤ (2:ℝ)^m.card := by
  unfold Zc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : Finset ↥(mLabels m), (1:ℝ)) ?_ ?_
  · refine sum_le_sum fun S _ => ?_
    dsimp only
    split
    next ht =>
      have hne : (∑ a ∈ S, mWt n m a) ≠ 1/2 := ne_of_lt (ht.2.trans hr)
      rw [ite_eq_right hne, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    next => norm_num
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels, nsmul_eq_mul, mul_one]
  norm_cast

private lemma least_le_member {m : Multiset ℕ} {j : ℕ} (hj : j ∈ m) : least m ≤ j := by
  have hmem := Multiset.mem_toFinset.mpr hj
  have hne : m.toFinset.Nonempty := ⟨j, hmem⟩
  rw [least, dite_eq_left hne]
  exact Finset.min'_le _ _ hmem

lemma bounded {n t : ℕ} (ht : t ∈ marks n) (m : Multiset ℕ) : |f n t m| ≤ 1 := by
  have hw : |(t:ℝ)/n - 425/1000| ≤ 1 := by
    obtain ⟨hl, hr⟩ := (mem_filter.mp ht).2
    rw [abs_le]
    constructor <;> linarith
  unfold f
  split
  · norm_num
  split
  next hc =>
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      div_le_iff₀ (by norm_num), one_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hw).trans ?_
    refine (box_bound n m (l := 240/1000) (r := 309/1000) (by norm_num) (by norm_num)).trans ?_
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc.1).trans_eq (by norm_num)
  next => norm_num

lemma support {n t : ℕ} (ht : t ∈ marks n) (v : ℕ) (m : Multiset ℕ)
    (hf : f n t (v ::ₘ m) ≠ 0) : t ≤ v ∧ n ≤ (v-t)^2 := by
  have hv : least (v ::ₘ m) ≤ v := least_le_member (Multiset.mem_cons_self v m)
  unfold f at hf
  split at hf
  · exact (hf rfl).elim
  split at hf
  next hc =>
    exact ⟨hc.2.1.le.trans hv, hc.2.2.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right hv t) 2)⟩
  next => exact (hf rfl).elim

lemma small_card {n t : ℕ} (hn : 1 ≤ n) (ht : t ∈ marks n) (m : Multiset ℕ)
    (hs : m.sum = n) (hl : t < least m) : m.card ≤ 4 := by
  have hsum : m.card • t ≤ m.sum :=
    Multiset.card_nsmul_le_sum (fun _ hj => hl.le.trans (least_le_member hj))
  rw [nsmul_eq_mul, hs] at hsum
  by_contra hlarge
  have hfive : 5 * t ≤ n := (Nat.mul_le_mul_right t (by omega : 5 ≤ m.card)).trans hsum
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlow := (le_div_iff₀ hn').mp (mem_filter.mp ht).2.1
  have hhigh : (5:ℝ) * t ≤ n := by exact_mod_cast hfive
  linarith only [hn', hlow, hhigh]

end Above
