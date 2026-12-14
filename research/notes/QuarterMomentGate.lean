import QuarterRecovery
namespace QuarterFifth.Signed
open Finset ArithmeticFunction Filter Switch
open scoped Classical

theorem moment_gate (N : ℕ) :
    2 * mass N - moment N ≤ ((pairs N).card : ℝ) := by
  have he : (clean N).filter (fun p => cardFactors (N-p) = 1) = pairs N := by
    rw [← rough_pairs_eq]
    ext p
    simp only [clean, mem_filter, cardFactors_eq_one_iff_prime]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.squarefree⟩,h.2⟩⟩
  rw [← he]
  unfold mass moment
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, mul_sum,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨_,hprime,_,_,hm,h5⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hl := cardFactors_pos_iff_one_lt.mpr hm
  have hu := Conjectures.Goldbach.RoughFifthBridge_aux.cardFactors_le_four
    (N-p) N hm (by have := hprime.pos; omega) h5
  interval_cases h : cardFactors (N-p) <;> norm_num

theorem moment_alone :
    ∀ᶠ N : ℕ in atTop, Even N → moment N ≤ 1.80 * mass N →
      0.324372 * theta N ≤ ((pairs N).card : ℝ) := by
  filter_upwards [Recovery.clean_gain] with N h he ha
  linarith only [moment_gate N,ha,(h he).1,(h he).2]

theorem strict_gate (N : ℕ) (h : moment N < 2 * mass N) :
    ∃ p : ℕ, p.Prime ∧ (N-p).Prime ∧ p ≤ N := by
  have ht : (0:ℝ) < (pairs N).card := by linarith only [moment_gate N,h]
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (pairs N).card by exact_mod_cast ht)
  obtain ⟨hc,hq⟩ := mem_filter.mp hp
  have hl := hq.two_le
  exact ⟨p,(mem_filter.mp hc).2.1,hq,by omega⟩
end QuarterFifth.Signed
#print axioms QuarterFifth.Signed.moment_alone
#print axioms QuarterFifth.Signed.strict_gate
