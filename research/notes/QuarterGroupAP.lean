import QuarterFlexible
namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

theorem row_mult (S : BoundingSieve) (N e : ℕ) (he : e ∣ S.prodPrimes)
    (hs : ∀ n ∈ S.support, n ≤ N) :
    (∑ d ∈ S.prodPrimes.divisors with e ∣ d, row S N d) = S.multSum e := by
  let g := Nat.gcd S.prodPrimes
  have hg : ∀ n ∈ S.support, g n ∈ S.prodPrimes.divisors :=
    fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,S.prodPrimes_ne_zero⟩
  change _ = ∑ n ∈ S.support, if e ∣ n then S.weights n else 0
  rw [← sum_fiberwise_of_maps_to hg, sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [row_eq S N d hd hs, ite_sum_zero]
  apply sum_congr rfl
  intro n hn
  have h : e ∣ d ↔ e ∣ n := by
    rw [← (mem_filter.mp hn).2]
    exact ⟨fun h => h.trans (Nat.gcd_dvd_right _ _), Nat.dvd_gcd he⟩
  simp only [h]

theorem group_AP (S : BoundingSieve) (N q : ℕ) (w c : ℕ → ℝ)
    (hs : ∀ n ∈ S.support, n ≤ N)
    (hc : ∀ d ∈ S.prodPrimes.divisors,
      (∑ e ∈ S.prodPrimes.divisors with e ∣ d, c e) =
        if Nat.minFac d = q then loss w d else 0) :
    (∑ d ∈ S.prodPrimes.divisors with Nat.minFac d = q,
      (loss w d * canonical S d - loss w d * row S N d)) =
    -∑ e ∈ S.prodPrimes.divisors, c e * S.rem e := by
  let T := S.prodPrimes.divisors
  let f := fun d => canonical S d - row S N d
  calc
    _ = ∑ d ∈ T, ∑ e ∈ T, if e ∣ d then c e * f d else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← sum_mul, hc d hd]
      by_cases h : Nat.minFac d = q <;> simp [h,f,mul_sub]
    _ = _ := by
      rw [sum_comm,← sum_neg_distrib]
      apply sum_congr rfl
      intro e he
      rw [← sum_filter, ← mul_sum]
      unfold f T
      rw [sum_sub_distrib,canonical_sums S e he,row_mult S N e (Nat.dvd_of_mem_divisors he) hs,
        BoundingSieve.rem]
      ring
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.group_AP
