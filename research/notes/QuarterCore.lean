import QuarterTwoBand
namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

/-- A row has one unit of loss per failed odd prefix at its smallest prime. -/
theorem core_count {P D d q : ℕ} {T : Finset ℕ}
    (hP : Squarefree P) (hd : d ∣ P) (hn : d ≠ 1)
    (hf : d.primeFactors = insert q T) (hqt : q ∉ T)
    (hq : q.Prime) (hD : q < D) (hm : ∀ p ∈ T, q ≤ p) :
    loss (lowerRosserWeight P D) d =
      ((T.powerset.filter (LowerRosserBoundarySet D q)).card : ℝ) := by
  have hs := Squarefree.squarefree_of_dvd hd hP
  have eq : (∑ e ∈ d.divisors, lowerRosserWeight P D e) =
      ∑ s ∈ d.primeFactors.powerset, lowerRosserSetWeight D s := by
    rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hs]
    apply sum_congr rfl
    intro s h
    have sub := mem_powerset.mp h
    have hp : ∀ p ∈ s, Nat.Prime p := fun p h => Nat.prime_of_mem_primeFactors (sub h)
    have hpf : (s.prod id).primeFactors = s := by
      simpa only [id_eq] using Nat.primeFactors_prod hp
    have hdv : s.prod id ∈ P.divisors := by
      refine Nat.mem_divisors.mpr ⟨dvd_trans ?_ hd,hP.ne_zero⟩
      simpa only [id_eq,Nat.prod_primeFactors_of_squarefree hs] using
        prod_dvd_prod_of_subset s d.primeFactors id sub
    unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
    rw [hpf]
    simp only [hdv,true_and]
  unfold loss
  rw [ite_eq_right hn,eq,hf,sum_powerset_insert hqt,← sum_add_distrib,
      zero_sub,← sum_neg_distrib,card_eq_sum_ones,Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro s h
  have sub := mem_powerset.mp h
  have he := lowerRosserSetWeight_insert_min_pair_all (fun _ => 1) (D := D)
    (show q ∉ s from fun hh => hqt (sub hh)) hq hD (fun p hp => hm p (sub hp))
  simp only [one_mul,sub_self,zero_mul,zero_sub] at he
  rw [he,neg_neg]
  norm_num

/-- The core itself fits below D when the prime cutoff squared is below D. -/
theorem core_below {q D : ℕ} {s : Finset ℕ} (_hq : q.Prime)
    (hmin : ∀ p ∈ s, q < p) (hsmall : ∀ p ∈ s, p*p < D)
    (hb : LowerRosserBoundarySet D q s) :
    q * s.prod id < D := by
  have hn : s.Nonempty := by
    by_contra h
    exact hb.1 (by simp [not_nonempty_iff_eq_empty.mp h])
  let r := s.min' hn
  have hr : r ∈ s := min'_mem _ _
  let t := s.erase r
  have he : s = insert r t := (insert_erase hr).symm
  have hrt : r ∉ t := notMem_erase _ _
  by_cases ht : t.Nonempty
  · let p := t.min' ht
    have hp : p ∈ t := min'_mem _ _
    have hs := (mem_erase.mp hp).2
    have hrp : r < p := lt_of_le_of_ne (min'_le _ _ hs) (mem_erase.mp hp).1.symm
    have hf : s.filter (fun x => p ≤ x) = t := by
      ext x
      rw [mem_filter]
      exact ⟨fun h => mem_erase.mpr ⟨fun hx => (not_le.mpr hrp) (hx ▸ h.2),h.1⟩,
        fun h => ⟨(mem_erase.mp h).2,min'_le _ _ h⟩⟩
    have htEven : Even t.card := by
      have h := hb.1
      rw [he,card_insert_of_notMem hrt,Nat.even_add_one] at h
      exact not_not.mp h
    have h := hb.2.2.1 p hs (by rwa [hf])
    rw [hf] at h
    rw [he,prod_insert hrt,id_eq,← mul_assoc,mul_comm _ (t.prod id)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by
      rw [sq]; exact Nat.mul_le_mul (hmin p hs).le hrp.le)) h
  · have he' : s = {r} := by rw [he,not_nonempty_iff_eq_empty.mp ht]; rfl
    rw [he',prod_singleton,id_eq]
    exact (Nat.mul_le_mul_right r (hmin r hr).le).trans_lt (hsmall r hr)
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.core_count
#print axioms QuarterFifth.Recovery.core_below
