import QuarterMomentGate
namespace QuarterFifth.Signed
open Finset ArithmeticFunction Filter Switch
open scoped Classical


noncomputable def third (N : ℕ) : ℝ :=
  ((clean N).filter fun p => cardFactors (N-p) = 3).card

theorem moment_exact (N : ℕ) :
    2 * mass N - moment N + third N + 2 * fourth N = ((pairs N).card : ℝ) := by
  have he : (clean N).filter (fun p => cardFactors (N-p) = 1) = pairs N := by
    rw [← rough_pairs_eq]
    ext p
    simp only [clean, mem_filter, cardFactors_eq_one_iff_prime]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.squarefree⟩,h.2⟩⟩
  rw [← he]
  unfold mass moment third fourth
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,hprime,_,_,hm,h5⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hl := cardFactors_pos_iff_one_lt.mpr hm
  have hu := Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four
    (N-p) N hm (by have := hprime.pos; omega) h5
  interval_cases h : cardFactors (N-p) <;> norm_num


theorem moment_iff (N : ℕ) :
    moment N < 2 * mass N ↔ third N + 2 * fourth N < ((pairs N).card : ℝ) := by
  constructor <;> intro h <;> linarith only [h, moment_exact N]

theorem third_small {a b c N : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : a*b*c ≤ N) : a^3 ≤ N := by
  calc
    a^3 = a*a*a := by ring
    _ ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul_left a hab) (hab.trans hbc)
    _ ≤ N := h

theorem fourth_small {a b c d N : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : a*b*c*d ≤ N) : a^3 ≤ N ∧ b^3 ≤ N := by
  have ht : b^3 ≤ N := by
    apply third_small hbc hcd
    calc
        b*c*d ≤ a*(b*c*d) := Nat.le_mul_of_pos_left _ ha
        _ = a*b*c*d := by ring
        _ ≤ N := h
  exact ⟨(Nat.pow_le_pow_left hab 3).trans ht,ht⟩

end QuarterFifth.Signed
#print axioms QuarterFifth.Signed.moment_iff
#print axioms QuarterFifth.Signed.fourth_small
