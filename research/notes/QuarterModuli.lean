import QuarterFirst
import QuarterGroup
namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

theorem sign_order {D q r : ℕ} {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hq : firstSign D q s ≠ 0) (hr : firstSign D r s ≠ 0) : ¬ q < r := by
  intro h
  unfold firstSign at hq hr
  split at hq <;> [skip; contradiction]
  split at hr <;> [skip; contradiction]
  rename_i a b
  let t := s.filter (r < ·)
  have hn : r ∉ t := by simp [t]
  have hc := (lowerRosserBoundarySet_iff_cube_le hn (hp r b.1)
    (fun _ hx => (mem_filter.mp hx).2.le)).mp b.2
  have he : (s.filter (q < ·)).filter (r ≤ ·) = insert r t := by
    ext x
    simp only [mem_filter,mem_insert,t]
    constructor
    · rintro ⟨⟨hx,_⟩,hrx⟩
      exact (eq_or_lt_of_le hrx).elim (fun e => Or.inl e.symm) (fun l => Or.inr ⟨hx,l⟩)
    · rintro (rfl|⟨hx,l⟩)
      · exact ⟨⟨b.1,h⟩,le_rfl⟩
      · exact ⟨⟨hx,h.trans l⟩,l.le⟩
  have hev : Even (insert r t).card := by
    rw [card_insert_of_notMem hn,Nat.even_add_one]
    exact hc.1
  have hl := a.2.2.2.1 r (mem_filter.mpr ⟨b.1,h⟩) (by rwa [he])
  rw [he,prod_insert hn,id_eq] at hl
  apply (not_lt.mpr hc.2.2.2)
  change t.prod id * r^3 < D
  convert hl using 1
  ring

theorem sign_cost (D e : ℕ) (Q : Finset ℕ) (x : ℝ) :
    (∑ q ∈ Q, |firstSign D q e.primeFactors * x|) ≤ |x| := by
  have hp : ∀ p ∈ e.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  by_cases h : ∃ q ∈ Q, firstSign D q e.primeFactors ≠ 0
  · obtain ⟨q,hq,hne⟩ := h
    rw [sum_eq_single_of_mem q hq]
    · rw [abs_mul]
      unfold firstSign
      split <;> simp [abs_pow]
    · intro r _ hr
      have hz : firstSign D r e.primeFactors = 0 := by
        by_contra hn
        exact hr (le_antisymm (not_lt.mp (sign_order hp hne hn)) (not_lt.mp (sign_order hp hn hne)))
      simp [hz]
  · push Not at h
    rw [sum_eq_zero fun q hq => by simp [h q hq]]
    exact abs_nonneg _

theorem split_moduli (D : ℕ) (T Q : Finset ℕ) (R : ℕ → ℝ) :
    (∑ q ∈ Q, max (-(∑ e ∈ T, firstSign D q e.primeFactors * R e)) 0) ≤
    (∑ e ∈ T with e < D, |R e|) +
    ∑ q ∈ Q, max (-(∑ e ∈ T with ¬ e < D, firstSign D q e.primeFactors * R e)) 0 := by
  let a := fun q e : ℕ => firstSign D q e.primeFactors * R e
  have h : (∑ q ∈ Q, ∑ e ∈ T with e < D, |a q e|) ≤ ∑ e ∈ T with e < D, |R e| := by
    rw [sum_comm]
    exact sum_le_sum fun e _ => sign_cost D e Q (R e)
  refine le_trans ?_ (add_le_add_left h _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  change max (-(∑ e ∈ T, a q e)) 0 ≤ _
  rw [← sum_filter_add_sum_filter_not T (fun e => e < D) (a q)]
  have h1 := abs_sum_le_sum_abs (fun e => a q e) (T.filter (· < D))
  have h2 := neg_le_abs (∑ e ∈ T with e < D, a q e)
  have h3 := le_max_left (-(∑ e ∈ T with ¬ e < D, a q e)) (0:ℝ)
  have h4 := le_max_right (-(∑ e ∈ T with ¬ e < D, a q e)) (0:ℝ)
  have h5 := abs_nonneg (∑ e ∈ T with e < D, a q e)
  apply max_le <;> dsimp [a] at * <;> linarith only [h1,h2,h3,h4,h5]

theorem group_of_moduli (S : BoundingSieve) (N D : ℕ)
    (hs : ∀ n ∈ S.support, n ≤ N)
    (hD : 1 < D) (hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D)
    (h : (∑ e ∈ S.prodPrimes.divisors with e < D, |S.rem e|) +
      (∑ q ∈ S.prodPrimes.divisors.image Nat.minFac,
        max (-(∑ e ∈ S.prodPrimes.divisors with ¬ e < D,
          firstSign D q e.primeFactors * S.rem e)) 0) ≤
      0.17 * (canonical S 1 - S.totalMass * S.mainSum (lowerRosserWeight S.prodPrimes D))) :
    GroupBound S N D := by
  unfold GroupBound grouped
  refine le_trans ?_ ((split_moduli D _ _ S.rem).trans h)
  apply sum_le_sum
  intro q _
  exact le_of_eq (congrArg (fun x : ℝ => max x 0) (first_AP S N D q hs hD hd))
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.group_of_moduli
