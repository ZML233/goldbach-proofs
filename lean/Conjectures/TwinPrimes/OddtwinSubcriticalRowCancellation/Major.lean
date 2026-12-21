import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Piece

namespace SubCompress
open Hat SubRectSelected EightSecondProof Finset
open scoped Classical

private lemma on_interval (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (t : ℝ) (ht : t ∈ I) : |w c t| ≤ 1 := by
  obtain ⟨hl, hu⟩ := hi t ht
  exact w_bound c hc t ⟨(by norm_num : (0:ℝ) ≤ 6/25).trans hl, hu.trans (by norm_num)⟩

lemma piece_le_major (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (n : ℕ) (m : Multiset ℕ) : |SubCompress.piece c I n m| ≤ major I n m := by
  unfold SubCompress.piece major
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U _ => ?_)
  split
  next h =>
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (sq_nonneg (P (1/100) (1/100) n m U))]
    exact mul_le_of_le_one_left (sq_nonneg _) (on_interval c hc I hi _ h.2)
  · exact abs_zero.le

lemma cut_le_gate (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (n : ℕ) (m : Multiset ℕ) : |cut c I n m| ≤ SubCompress.gate I n m := by
  unfold cut SubCompress.gate B raw
  split
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U _ => ?_)
    split
    next h =>
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact on_interval c hc I hi _ h
    · exact abs_zero.le
  · exact abs_zero.le

lemma gate_le_major (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) :
    SubCompress.gate I n m ≤ major I n m := by
  unfold SubCompress.gate major
  split
  next hm =>
    refine le_of_eq (sum_congr rfl fun U _ => ?_)
    have hu : ∀ x ∈ U, 1/10 ≤ (x.1.1:ℝ)/n := by
      intro x _
      have h : x.1.2 < m.count x.1.1 := (mem_mLabels m x.1).mp x.2
      exact hm _ (Multiset.count_pos.mp (by omega))
    rw [p_one (1/10) (1/100) (1/100) (by norm_num) le_rfl (by norm_num) n m hm U,
      one_pow]
    exact if_congr (and_iff_right hu).symm rfl rfl
  · exact sum_nonneg fun _ _ => by split <;> positivity

end SubCompress
