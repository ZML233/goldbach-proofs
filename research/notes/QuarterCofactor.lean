import QuarterMarked

namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve

/-- Each divisor may have its own roughness cutoff. -/
theorem cofactor_swap (S : BoundingSieve) (N Y : ℕ) (T : Finset ℕ) (L : ℕ → ℕ)
    (hs : ∀ n ∈ S.support, n ≤ N) (hy : ∀ d ∈ T, Y < d)
    (hl : ∀ d ∈ T, (L d).Coprime d) :
    (∑ d ∈ T, countAt S d (L d)) =
      ∑ m ∈ range (N/(Y+1)+1), ∑ d ∈ T with
        (L d).Coprime m ∧ d*m ∈ S.support, S.weights (d*m) := by
  simp_rw [sum_filter]
  rw [sum_comm (s := range (N/(Y+1)+1))]
  apply sum_congr rfl
  intro d hd
  rw [switch_above S N d _ Y hs (hy d hd) (hl d hd),sum_filter]

theorem triple_charge (k : ℕ) (hk : k ≤ 5) :
    2 * (k-1).choose 2 ≤ k.choose 2 + 2 * (if k = 5 then 1 else 0) := by
  interval_cases k <;> decide

/-- If all five factors occur, deleting any one leaves at most z^4. -/
theorem edge_factor (n a r z : ℕ) (h : n = a*r) (hr : r ≤ z^4) :
    n ≤ a*z^4 := h.le.trans (Nat.mul_le_mul_left _ hr)

theorem weighted_charge (T : Finset ℕ) (w triples pairs edge : ℕ → ℝ)
    (hw : ∀ n ∈ T, 0 ≤ w n)
    (hc : ∀ n ∈ T, 2 * triples n ≤ pairs n + 2 * edge n) :
    (∑ n ∈ T, w n * triples n) ≤
      (∑ n ∈ T, w n * pairs n)/2 + ∑ n ∈ T, w n * edge n := by
  rw [sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  linarith only [mul_le_mul_of_nonneg_left (hc n hn) (hw n hn)]

theorem cofactor_budget {band rest b : ℝ}
    (h : band ≤ 0.017*b) (hr : rest ≤ 0.03168998*b) :
    band + rest ≤ 0.04868998*b := by
  linarith

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.cofactor_swap
#print axioms QuarterFifth.Recovery.triple_charge
#print axioms QuarterFifth.Recovery.edge_factor
#print axioms QuarterFifth.Recovery.weighted_charge
#print axioms QuarterFifth.Recovery.cofactor_budget
