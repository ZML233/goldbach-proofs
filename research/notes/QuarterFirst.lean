import QuarterCore
import QuarterGroupAP
namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

noncomputable def firstSign (D q : ℕ) (s : Finset ℕ) : ℝ :=
  if q ∈ s ∧ LowerRosserBoundarySet D q (s.filter (q < ·)) then
    (-1:ℝ) ^ (s.filter (· < q)).card else 0

theorem sign_sum (D q r : ℕ) (T : Finset ℕ) (hm : ∀ p ∈ T, r < p)
    (hr : r ∉ T) :
    (∑ s ∈ (insert r T).powerset, firstSign D q s) =
      if r = q then ((T.powerset.filter (LowerRosserBoundarySet D r)).card : ℝ) else 0 := by
  rw [sum_powerset_insert hr,← sum_add_distrib]
  split
  next he =>
    subst q
    rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
    apply sum_congr rfl
    intro s hs
    have h := fun p hp => hm p (mem_powerset.mp hs hp)
    have hn : r ∉ s := fun hh => hr (mem_powerset.mp hs hh)
    have ha : s.filter (r < ·) = s := filter_true_of_mem h
    have hb : s.filter (· < r) = ∅ := filter_false_of_mem fun p hp => not_lt.mpr (h p hp).le
    simp [firstSign,hn,filter_insert,ha,hb]
  next he =>
    apply sum_eq_zero
    intro s hs
    rcases lt_or_gt_of_ne he with h|h
    · have hn : r ∉ s.filter (· < q) := fun hh => hr (mem_powerset.mp hs (mem_filter.mp hh).1)
      simp [firstSign,filter_insert,h,not_lt.mpr h.le,Ne.symm he,card_insert_of_notMem hn,pow_succ]
      split <;> ring
    · have hn : q ∉ s := fun hh => (not_lt.mpr h.le) (hm q (mem_powerset.mp hs hh))
      simp [firstSign,hn,Ne.symm he]

theorem first_transform {P D : ℕ} (hP : Squarefree P) (hD : 1 < D)
    (hd : ∀ p ∈ P.primeFactors, p < D) (q d : ℕ) (hdv : d ∈ P.divisors) :
    (∑ e ∈ P.divisors with e ∣ d, firstSign D q e.primeFactors) =
      if d.minFac = q then loss (lowerRosserWeight P D) d else 0 := by
  have hd' := Nat.dvd_of_mem_divisors hdv
  have ht : P.divisors.filter (· ∣ d) = d.divisors := by
    ext e
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,(Nat.pos_of_mem_divisors hdv).ne'⟩,
      fun h => ⟨⟨h.1.trans hd',hP.ne_zero⟩,h.1⟩⟩
  rw [ht]
  by_cases hn : d = 1
  · subst d
    have he : (1:ℕ).primeFactors = ∅ := by simp
    simp only [Nat.divisors_one,sum_singleton,firstSign,he,notMem_empty,false_and,ite_false]
    simp [loss,lowerRosserWeight,hP.ne_zero,hD,LowerRosserAdmissible,LowerRosserAdmissibleSet]
    intro _
    rw [ite_eq_left (by rintro p _ rfl; simpa using hD),sub_self]
  have hs := Squarefree.squarefree_of_dvd hd' hP
  let r := d.minFac
  let T := d.primeFactors.erase r
  have hp : r.Prime := Nat.minFac_prime hn
  have hr : r ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,Nat.minFac_dvd _,(Nat.pos_of_mem_divisors hdv).ne'⟩
  have hf : d.primeFactors = insert r T := (insert_erase hr).symm
  have hm : ∀ p ∈ T, r < p := by
    intro p h
    obtain ⟨hne,hp'⟩ := mem_erase.mp h
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp').two_le
      (Nat.dvd_of_mem_primeFactors hp')) hne.symm
  have hrT : r ∉ T := notMem_erase _ _
  have hl := core_count hP hd' hn hf hrT hp (hd r (Nat.primeFactors_mono hd' hP.ne_zero hr))
    (fun p h => (hm p h).le)
  rw [hl,Internal.sum_divisors_eq_sum_primeFactors_powerset hs]
  refine Eq.trans ?_ (sign_sum D q r T hm hrT)
  rw [← hf]
  apply sum_congr rfl
  intro s h
  have hh : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp h hp)
  simp only [id_eq, Nat.primeFactors_prod hh]

theorem first_AP (S : BoundingSieve) (N D q : ℕ) (hs : ∀ n ∈ S.support, n ≤ N)
    (hD : 1 < D) (hd : ∀ p ∈ S.prodPrimes.primeFactors, p < D) :
    let w := lowerRosserWeight S.prodPrimes D
    (∑ d ∈ S.prodPrimes.divisors with Nat.minFac d = q,
      (loss w d * canonical S d - loss w d * row S N d)) =
    -∑ e ∈ S.prodPrimes.divisors, firstSign D q e.primeFactors * S.rem e :=
  group_AP S N q _ _ hs (first_transform S.prodPrimes_squarefree hD hd q)
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.first_AP
