import Mathlib

private lemma rmq_sqfree (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have hpa : a.Prime := hT a (Finset.mem_insert_self a s)
    refine ⟨?_, hpa.squarefree, ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))⟩
    apply Nat.Coprime.prod_right
    intro i hi
    have hpi := hT i (Finset.mem_insert_of_mem hi)
    exact (Nat.coprime_primes hpa hpi).2 (by rintro rfl; exact ha hi)

private lemma rmq_pf (q m : ℕ) (hq : Squarefree q) (hq0 : q ≠ 0) (hm0 : m ≠ 0) :
    m.primeFactors = ((q * m).primeFactors \ q.primeFactors) ∪
      q.primeFactors.filter (fun p => p ^ 2 ∣ q * m) := by
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpm, -⟩
    by_cases hpq : p ∣ q
    · right
      refine ⟨⟨hp, hpq, hq0⟩, ?_⟩
      rw [pow_two]; exact mul_dvd_mul hpq hpm
    · left
      exact ⟨⟨hp, dvd_mul_of_dvd_right hpm q, mul_ne_zero hq0 hm0⟩, fun h => hpq h.2.1⟩
  · rintro (⟨⟨hp, hpn, -⟩, hnot⟩ | ⟨⟨hp, hpq, -⟩, hsq⟩)
    · refine ⟨hp, ?_, hm0⟩
      rcases (Nat.Prime.dvd_mul hp).1 hpn with h | h
      · exact absurd ⟨hp, h, hq0⟩ hnot
      · exact h
    · refine ⟨hp, ?_, hm0⟩
      obtain ⟨t, rfl⟩ := hpq
      have hpt : ¬ p ∣ t := by
        intro h
        have h1 : p * p ∣ p * t := mul_dvd_mul_left p h
        have h2 := hq p h1
        exact hp.ne_one (Nat.isUnit_iff.1 h2)
      rw [pow_two, mul_assoc] at hsq
      have h2 : p ∣ t * m := (Nat.mul_dvd_mul_iff_left hp.pos).1 hsq
      rcases (Nat.Prime.dvd_mul hp).1 h2 with h | h
      · exact absurd h hpt
      · exact h

theorem Conjectures.Goldbach.RoughMarkedQuotientPrimes : (by
  classical
  exact ∀ (n : ℕ) (F : Finset ℕ → Finset ℕ → ℝ),
    0 < n →
    (∑ q ∈ n.divisors.filter (fun q => Squarefree q),
      F q.primeFactors (n / q).primeFactors) =
    ∑ T ∈ n.primeFactors.powerset,
      F T ((n.primeFactors \ T) ∪ T.filter (fun p => p ^ 2 ∣ n))) := by
  classical
  intro n F hn
  refine Finset.sum_nbij' (fun q => q.primeFactors) (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Nat.mem_divisors] at hq
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hq.1.1 hq.1.2
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, hn.ne'⟩, rmq_sqfree T (fun p hp => Nat.prime_of_mem_primeFactors (hT hp))⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hT) (Nat.prod_primeFactors_dvd n)
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact Nat.prod_primeFactors_of_squarefree hq.2
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hT hp))
  · intro q hq
    rw [Finset.mem_filter, Nat.mem_divisors] at hq
    obtain ⟨⟨⟨m, rfl⟩, hn0⟩, hsq⟩ := hq
    have hq0 : q ≠ 0 := left_ne_zero_of_mul hn0
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hq0)]
    have key := rmq_pf q m hsq hq0 hm0
    exact congrArg (F q.primeFactors) (by convert key using 2)
