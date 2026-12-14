import QuarterTailStep

namespace QuarterFifth.Recovery
open Finset

/-- A row is a parent product. A column fixes the product left after
    one prime has been marked and removed. -/
theorem marked_parent (I J : Finset ℕ) (v w : ℕ → ℝ) (M : ℕ → ℕ → ℝ)
    {L t : ℝ} (hL : 0 < L)
    (hrow : ∀ i ∈ I, L * v i ≤ ∑ j ∈ J, M i j)
    (hcol : ∀ j ∈ J, ∑ i ∈ I, M i j ≤ t * w j) :
    I.sum v ≤ t * J.sum w / L := by
  apply (le_div_iff₀ hL).mpr
  rw [mul_comm _ L, mul_sum, mul_sum]
  exact (sum_le_sum hrow).trans ((sum_comm).le.trans (sum_le_sum hcol))

/-- The support of a square weight must include its forced modulus
    when the multiplier 1 is present. -/
theorem forced_barrier {c Y : ℕ} (h : Y < c) (D : Finset ℕ) (h1 : 1 ∈ D) :
    ¬ (∀ d ∈ D, ∀ e ∈ D, c * Nat.lcm d e ≤ Y) := by
  intro ha
  have ht := ha 1 h1 1 h1
  simp at ht
  exact (not_le.mpr h) ht

theorem tail_improve {p q u : ℝ} (h : p ≤ q) (hr : p ≤ u) :
    p ≤ min q u := le_min h hr

theorem marked_budget {b smallChild oddBand evenBand triples rest : ℝ}
    (hc : smallChild ≤ 0.00000001*b)
    (ho : oddBand ≤ 0.0036*b) (he : evenBand ≤ 0.0013*b)
    (ht : triples ≤ 0.0138*b) (hr : rest ≤ 0.04868998*b) :
    smallChild + oddBand + evenBand + triples + rest ≤ 0.06738999*b := by
  linarith

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.marked_parent
#print axioms QuarterFifth.Recovery.forced_barrier
#print axioms QuarterFifth.Recovery.tail_improve
#print axioms QuarterFifth.Recovery.marked_budget
