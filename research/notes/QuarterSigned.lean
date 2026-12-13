import QuarterSharpStandalone

namespace QuarterFifth.Signed
open Finset ArithmeticFunction Filter Switch
open scoped Classical

noncomputable def mass (N : ℕ) : ℝ := (clean N).card
noncomputable def moment (N : ℕ) : ℝ :=
  ∑ p ∈ clean N, (cardFactors (N-p) : ℝ)
noncomputable def bias (N : ℕ) : ℝ :=
  ∑ p ∈ clean N, (-1 : ℝ) ^ cardFactors (N-p)
noncomputable def fourth (N : ℕ) : ℝ :=
  ((clean N).filter fun p => cardFactors (N-p) = 4).card

theorem identity (N : ℕ) :
    4 * ((pairs N).card : ℝ) =
      5 * mass N - 2 * moment N - bias N + 4 * fourth N := by
  have he : (clean N).filter (fun p => cardFactors (N-p) = 1) = pairs N := by
    rw [← rough_pairs_eq]
    ext p
    simp only [clean, mem_filter, cardFactors_eq_one_iff_prime]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.squarefree⟩,h.2⟩⟩
  rw [← he]
  unfold mass moment bias fourth
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,hprime,_,_,hm,h5⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hl := cardFactors_pos_iff_one_lt.mpr hm
  have hu := Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four
    (N-p) N hm (by have := hprime.pos; omega) h5
  interval_cases h : cardFactors (N-p) <;> norm_num

theorem lower (N : ℕ) :
    5 * mass N - 2 * moment N - bias N ≤ 4 * ((pairs N).card : ℝ) := by
  rw [identity]
  have h : 0 ≤ fourth N := by unfold fourth; positivity
  linarith

/-- Sufficient conditions only. No analytic estimate is postulated as an axiom. -/
theorem target (N : ℕ) (hc : 2.60 * theta N ≤ mass N)
    (ha : moment N ≤ 1.80 * mass N) (hb : bias N ≤ 0.04 * theta N) :
    0.90 * theta N ≤ ((pairs N).card : ℝ) := by
  linarith only [lower N,hc,ha,hb]

/-- Optimal affine minorant in the span of 1, k and (-1)^k on layers 1..4,
    whenever the comparison distribution can move all fourth mass to zero. -/
theorem optimal (a b c r s t u : ℝ)
    (h1 : a+b-c ≤ 1) (h2 : a+2*b+c ≤ 0) (h3 : a+3*b-c ≤ 0)
    (hr : u ≤ r) (hs : 0 ≤ s+u) (ht : 0 ≤ t+u) :
    a*(r+s+t+u) + b*(r+2*s+3*t+4*u) + c*(-r+s-t+u) ≤ r-u := by
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right h2 hs, mul_le_mul_of_nonneg_right h3 ht]
end QuarterFifth.Signed

#print axioms QuarterFifth.Signed.identity
#print axioms QuarterFifth.Signed.target
#print axioms QuarterFifth.Signed.optimal

namespace QuarterFifth.Signed
/-- Sharp threshold in a relaxed population model with perfect parity balance.
    The populations need not be realizable by any integer N. -/
theorem balanced_threshold (m : ℝ) (hm : 0 ≤ m) :
    (∀ r s t u : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → 0 ≤ u →
      m ≤ r+s+t+u → r+2*s+3*t+4*u ≤ 1.8*(r+s+t+u) →
      -r+s-t+u = 0 → 0.90 ≤ r) ↔ 18/7 ≤ m := by
  constructor
  · intro h
    have hr := h (7*m/20) (m/2) (3*m/20) 0
      (by positivity) (by positivity) (by positivity) le_rfl
      (by linarith) (by linarith) (by ring)
    linarith
  · intro h r s t u _ _ _ hu hc ha hb
    linarith
end QuarterFifth.Signed
#print axioms QuarterFifth.Signed.balanced_threshold
