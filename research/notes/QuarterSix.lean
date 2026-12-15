import QuarterCofactor

namespace QuarterFifth.Recovery
open Finset

/-- Count the exceptional pair surcharge in units of one sixth. -/
theorem six_charge (k : ℕ) (hk : k ≤ 6) :
    6 * (k-1).choose 2 ≤ 3 * k.choose 2 +
      (if k = 6 then k.choose 2 else 0) + (if k = 5 then 6 else 0) := by
  interval_cases k <;> decide

theorem six_pair_cap {x a b c d r t N : ℕ}
    (ha : x ≤ a) (hb : x ≤ b) (hc : x ≤ c) (hd : x ≤ d)
    (hn : r*t*(a*b*c*d) < N) : r*t*x^4 < N := by
  have h : x*x*x*x ≤ a*b*c*d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  rw [show x^4 = x*x*x*x by ring]
  exact (Nat.mul_le_mul_left _ h).trans_lt hn

theorem six_weighted (T : Finset ℕ) (w triples pairs small edge : ℕ → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i)
    (h : ∀ i ∈ T, 6 * triples i ≤ 3 * pairs i + small i + 6 * edge i) :
    6 * (∑ i ∈ T, w i * triples i) ≤
      3 * (∑ i ∈ T, w i * pairs i) + (∑ i ∈ T, w i * small i) +
      6 * (∑ i ∈ T, w i * edge i) := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (h i hi) (hw i hi)]

/-- Independent draws of four bin labels give six identical pair marginals. -/
theorem pair_floor {p m : ℝ} (h : 3*m ≤ 6*p) : m/2 ≤ p := by
  linarith

theorem six_budget {b actual model rest : ℝ}
    (ha : actual ≤ 0.0469*b) (hm : 0.0008*b ≤ model)
    (hr : rest ≤ 0.00358998*b) :
    actual - model + rest ≤ 0.04968998*b := by
  linarith

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.six_charge
#print axioms QuarterFifth.Recovery.six_pair_cap
#print axioms QuarterFifth.Recovery.six_weighted
#print axioms QuarterFifth.Recovery.pair_floor
#print axioms QuarterFifth.Recovery.six_budget
