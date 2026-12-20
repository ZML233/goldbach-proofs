import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEnd

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem choosePotentials (h : target) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∃ u v : V → ℝ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ e ∈ goal n, mass e * err u v e) ≤ ε * n := by
  obtain ⟨N, hN, hn⟩ := h ε he
  change ∀ n : ℕ, N ≤ n → Even n → ∃ u v : ℕ → ℝ,
    (∑ e ∈ goal n, mass e *
      |cost n e.1.1 * cost n e.1.2 - u e.2.1 - v e.2.2|) ≤ ε * n at hn
  choose! u v huv using hn
  refine ⟨N, hN, fun i => u i.1 i.2, fun i => v i.1 i.2, ?_⟩
  intro n hnN hEven
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (huv n hnN hEven)
  intro e he
  have ht : total e = n := (mem_filter.mp he).2.1
  simp only [err, w, row, col, ht]

private theorem evenCount (T : ℕ) (hT : 0 < T) :
    ((Icc T (32 * T)).filter Even).card ≤ 32 * T := by
  have hs : (Icc T (32 * T)).filter Even ⊆ Ioc 0 (32 * T) := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨lt_of_lt_of_le hT hl, hu⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hs

theorem chooseUpper (h : target) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∃ u v : V → ℝ, allCost Y u v ≤ 2048*ε*(Y:ℝ)^9600 := by
  obtain ⟨N, hN, u, v, huv⟩ := choosePotentials h ε he
  filter_upwards [eventually_ge_atTop N] with Y hY
  have hy : 0 < Y := lt_of_lt_of_le (by decide : 0 < 4) (hN.trans hY)
  let T := Y^4800
  have ht : N ≤ T := hY.trans (le_self_pow (show 1 ≤ Y from hy) (by decide : 4800 ≠ 0))
  let S := (Icc T (32 * T)).filter Even
  have hcard : (S.card : ℝ) ≤ ↑(32 * T : ℕ) := by
    exact_mod_cast evenCount T (pow_pos hy 4800)
  refine ⟨u, v, ?_⟩
  calc
    allCost Y u v ≤ ∑ _n ∈ S, ε * ↑(32 * T : ℕ) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hi, hev⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      exact (huv n (ht.trans hl) hev).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) he.le)
    _ = (S.card : ℝ) * (ε * ↑(32 * T : ℕ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (↑(32 * T : ℕ) : ℝ) * (ε * ↑(32 * T : ℕ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1024 * ε * (T : ℝ)^2 := by push_cast; ring
    _ ≤ 2048 * ε * (T : ℝ)^2 := by gcongr; norm_num
    _ = 2048 * ε * (Y : ℝ)^9600 := by rw [show T = Y^4800 from rfl, Nat.cast_pow, ← pow_mul]

end Mx
