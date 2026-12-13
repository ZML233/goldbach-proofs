import QuarterRecovery

namespace QuarterFifth.Recovery
open Finset MathlibNt.SieveTheory.LinearSieve
open scoped Classical

private lemma single_ok {p D : ℕ} :
    LowerRosserAdmissibleSet D {p} := by
  intro t ht hc
  have he : ({p} : Finset ℕ).filter (fun x => t ≤ x) = {p} := by simp [mem_singleton.mp ht]
  rw [he,card_singleton] at hc
  exact absurd hc (by decide)

private lemma single_weight {P D p : ℕ} (hp : p.Prime) (hd : p ∣ P)
    (hP : P ≠ 0) (hlt : p < D) : lowerRosserWeight P D p = -1 := by
  have h : LowerRosserAdmissible D p := by
    rw [LowerRosserAdmissible, hp.primeFactors]
    exact single_ok
  simp [lowerRosserWeight, Nat.mem_divisors, hd, hP, hlt, h, hp.primeFactors]

theorem pair_loss {P D q r : ℕ} (hP : Squarefree P) (hp : q*r ∣ P)
    (hq : q.Prime) (hr : r.Prime) (hlt : q < r) (hrD : r < D)
    (hcut : D ≤ r*q^3) :
    (∑ d ∈ (q*r).divisors, lowerRosserWeight P D d) = -1 := by
  have hqr : q ≠ r := hlt.ne
  have hf : (q*r).primeFactors = {q,r} := by
    rw [Nat.primeFactors_mul hq.ne_zero hr.ne_zero,hq.primeFactors,hr.primeFactors]
    simp
  have hn : ¬ LowerRosserAdmissible D (q*r) := by
    rw [LowerRosserAdmissible,hf]
    intro h
    have hfilter : ({q,r} : Finset ℕ).filter (fun p => q ≤ p) = {q,r} := by
      simp [hlt.le]
    have hh := h q (by simp) (by rw [hfilter]; simp [hqr])
    rw [hfilter, prod_insert (by simp [hqr]), prod_singleton] at hh
    change q*r*q^2 < D at hh
    exact not_lt_of_ge hcut (by convert hh using 1; ring)
  have hw : lowerRosserWeight P D (q*r) = 0 := by simp [lowerRosserWeight,hn]
  have h1 : lowerRosserWeight P D 1 = 1 := by
    have hD : 1 < D := hr.one_lt.trans hrD
    simp [lowerRosserWeight,Nat.mem_divisors,hP.ne_zero,hD,
      LowerRosserAdmissible,LowerRosserAdmissibleSet]
  have hq1 := single_weight hq (dvd_trans (dvd_mul_right q r) hp) hP.ne_zero (hlt.trans hrD)
  have hr1 := single_weight hr (dvd_trans (dvd_mul_left r q) hp) hP.ne_zero hrD
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset
    (Squarefree.squarefree_of_dvd hp hP), hf, powerset_insert]
  have he : ({r} : Finset ℕ).powerset = {∅,{r}} := by
    rw [show ({r} : Finset ℕ) = insert r ∅ by rfl, powerset_insert]
    simp
  rw [he, sum_union (by simp [disjoint_left, hqr.symm]; grind)]
  simp [sum_insert, h1,hr1]
  have hne : ({q} : Finset ℕ) ∉ ({({q,r} : Finset ℕ)} : Finset (Finset ℕ)) := by
    intro hh
    have ha := mem_singleton.mp hh
    have hb : r ∈ ({q} : Finset ℕ) := by rw [ha]; simp
    exact hqr (mem_singleton.mp hb).symm
  rw [sum_insert hne, sum_singleton]
  simp [hqr,hq1,hw]
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.pair_loss

namespace QuarterFifth.Recovery
open Finset MathlibNt.SieveTheory.LinearSieve OAI.LargePrimeGaps
open scoped Classical

theorem subset_gain (S : BoundingSieve) (D : ℕ)
    (hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D)
    (T : Finset ℕ) (ht : T ⊆ S.support)
    (h : ∀ n ∈ T, ∃ q r : ℕ, Nat.gcd S.prodPrimes n = q*r ∧
       q.Prime ∧ r.Prime ∧ q < r ∧ r < D ∧ D ≤ r*q^3) :
    ∑ n ∈ T, S.weights n ≤ gap S (lowerRosserWeight S.prodPrimes D) := by
  have hw := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero hd
  unfold gap
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun n _ _ =>
    mul_nonneg (S.weights_nonneg n) (sub_nonneg.mpr (hw _ (Nat.gcd_dvd_left _ _)))))
  apply sum_le_sum
  intro n hn
  obtain ⟨q,r,hg,hq,hr,hlt,hrD,hcut⟩ := h n hn
  have hp : q*r ∣ S.prodPrimes := hg ▸ Nat.gcd_dvd_left S.prodPrimes n
  have hne : q*r ≠ 1 := fun he => hq.ne_one (Nat.eq_one_of_dvd_one (he ▸ dvd_mul_right q r))
  rw [ite_eq_right (show S.prodPrimes.gcd n ≠ 1 from fun he => hne (hg.symm.trans he)), hg, pair_loss S.prodPrimes_squarefree hp hq hr hlt hrD hcut]
  norm_num
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.subset_gain

namespace QuarterFifth.Recovery
/-- If D is at the rejected pair boundary, even sieving just up to q
    after fixing qr would have remaining level at most q squared. -/
theorem residual_level {D q r : ℕ} (h : D ≤ r*q^3) :
    D ≤ (q*r)*q^2 := h.trans (by apply le_of_eq; ring)

/-- Exponent budget for a fresh sieve up to the fifth root after fixing qr.
    a,b are log_N q, log_N r. This concerns only the stated model. -/
theorem fresh_level {a b σ : ℝ} (hab : a ≤ b)
    (hcut : exponent/5 ≤ b + 3*a) (hnew : a + b + 2/5 < σ) :
    0.64999999 < σ := by
  unfold exponent at hcut
  linarith
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.fresh_level
