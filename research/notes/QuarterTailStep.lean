import QuarterMove

namespace QuarterFifth.Recovery
open Finset

/-- Convex averaging cannot change a common main term beyond its uniform error. -/
theorem cut_average (I : Finset ℕ) (w T : ℕ → ℝ) (c E : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    (ht : ∀ i ∈ I, |T i - c| ≤ E) :
    |(∑ i ∈ I, w i * T i) - c| ≤ E := by
  have h : (∑ i ∈ I, w i * T i) - c = ∑ i ∈ I, w i * (T i - c) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, w i * E := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (ht i hi) (hw i hi)
    _ = E := by rw [← sum_mul,hs,one_mul]

/-- A large sum must still exceed the shifted threshold after one term
    is removed. The weights are nonnegative logarithms. -/
theorem tail_point (I : Finset ℕ) (w : ℕ → ℝ) (u : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    (if u < I.sum w then u else 0) ≤
      ∑ i ∈ I, if u - w i < (I.erase i).sum w then w i else 0 := by
  split
  next h =>
    refine h.le.trans (sum_le_sum ?_)
    intro i hi
    have ht := add_sum_erase I w hi
    rw [ite_eq_left (show u - w i < (I.erase i).sum w by linarith)]
  next => exact sum_nonneg fun i hi => by split <;> first | exact hw i hi | exact le_rfl

theorem tail_grid_step (I : Finset ℕ) (a F : ℕ → ℝ) (u p δ : ℝ)
    (hu : 0 < u) (hF : ∀ i ∈ I, 0 ≤ F i)
    (ha : ∀ i ∈ I, a i ≤ δ)
    (h : u*p ≤ ∑ i ∈ I, a i * F i) :
    p ≤ (δ * ∑ i ∈ I, F i) / u := by
  apply (le_div_iff₀ hu).mpr
  rw [mul_comm p, mul_sum]
  exact h.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ha i hi) (hF i hi))

theorem even_child_bound (I : Finset ℕ) (Z B : ℕ → ℝ) (parent rem : ℝ)
    (hid : parent = rem - I.sum Z) (h : ∀ i ∈ I, Z i ≤ B i) :
    -parent ≤ |rem| + I.sum B := by
  linarith only [hid,neg_le_abs rem,sum_le_sum h]

theorem tail_budget {remaining smallChildren shortBand triples : ℝ} {b : ℝ}
    (hr : remaining ≤ 0.06458998*b) (hc : smallChildren ≤ 0.00000001*b)
    (hs : shortBand ≤ 0.0006*b) (ht : triples ≤ 0.0022*b) :
    remaining + smallChildren + shortBand + triples ≤ 0.06738999*b := by
  linarith

end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.tail_budget
#print axioms QuarterFifth.Recovery.cut_average
#print axioms QuarterFifth.Recovery.tail_point
#print axioms QuarterFifth.Recovery.tail_grid_step
#print axioms QuarterFifth.Recovery.even_child_bound
