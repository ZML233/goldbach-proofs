import QuarterThreshold

namespace QuarterFifth.Recovery
open Finset Filter OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

/-- Independent local weights on the exact gcd rows. -/
noncomputable def canonical (S : BoundingSieve) (d : ℕ) : ℝ :=
  S.totalMass * ((∏ p ∈ d.primeFactors, S.nu p) *
    ∏ p ∈ S.prodPrimes.primeFactors \ d.primeFactors, (1 - S.nu p))

private theorem cylinder (F A : Finset ℕ) (h : A ⊆ F) (v : ℕ → ℝ) :
    (∑ t ∈ F.powerset, if A ⊆ t then
      (∏ p ∈ t, v p) * ∏ p ∈ F \ t, (1 - v p) else 0) =
      ∏ p ∈ A, v p := by
  let g := fun p => if p ∈ A then (0 : ℝ) else 1 - v p
  calc
    _ = ∑ t ∈ F.powerset, (∏ p ∈ t, v p) * ∏ p ∈ F \ t, g p := by
      apply sum_congr rfl
      intro t _
      by_cases ht : A ⊆ t
      · rw [ite_eq_left ht]
        congr 1
        apply prod_congr rfl
        intro p hp
        exact (ite_eq_right (fun ha => (mem_sdiff.mp hp).2 (ht ha))).symm
      · obtain ⟨p,hp,hpt⟩ := Finset.not_subset.mp ht
        have hz : g p = 0 := by simp [g,hp]
        rw [ite_eq_right ht, prod_eq_zero (mem_sdiff.mpr ⟨h hp,hpt⟩) hz,mul_zero]
    _ = ∏ p ∈ F, (v p + g p) := (prod_add ..).symm
    _ = _ := by
      symm
      refine Eq.trans ?_ (prod_subset (f := fun p => v p + g p) h ?_)
      · exact prod_congr rfl (fun p hp => by simp [g,hp])
      · intro p _ hp
        simp [g,hp]

theorem canonical_sums (S : BoundingSieve) (e : ℕ) (he : e ∈ S.prodPrimes.divisors) :
    (∑ d ∈ S.prodPrimes.divisors with e ∣ d, canonical S d) = S.totalMass * S.nu e := by
  have hd := Nat.dvd_of_mem_divisors he
  have hsub := Nat.primeFactors_mono hd S.prodPrimes_ne_zero
  rw [sum_filter,Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree,
    ← S.prod_primeFactors_nu hd, ← cylinder _ _ hsub (fun p => S.nu p), mul_sum]
  apply sum_congr rfl
  intro t ht
  have hpr : ∀ p ∈ t, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  have hf : (t.prod id).primeFactors = t := by
    simpa only [id_eq] using Nat.primeFactors_prod hpr
  have hz : t.prod id ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hpr p h).ne_zero
  have heq : e ∣ t.prod id ↔ e.primeFactors ⊆ t := by
    constructor
    · intro h
      exact hf ▸ Nat.primeFactors_mono h hz
    · intro h
      have hh := prod_dvd_prod_of_subset e.primeFactors t id h
      simpa only [id_eq,Nat.prod_primeFactors_of_squarefree
        (Squarefree.squarefree_of_dvd hd S.prodPrimes_squarefree)] using hh
  simp only [canonical,hf,heq,mul_ite,mul_zero]

theorem canonical_pos (S : BoundingSieve) (hm : 0 < S.totalMass)
    {d : ℕ} (hd : d ∈ S.prodPrimes.divisors) : 0 < canonical S d := by
  unfold canonical
  rw [S.prod_primeFactors_nu (Nat.dvd_of_mem_divisors hd)]
  refine mul_pos hm (mul_pos (S.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd))
    (prod_pos fun p hp => sub_pos.mpr ?_))
  have h := Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1
  exact S.nu_lt_one_of_prime p h.1 h.2.1
end QuarterFifth.Recovery
