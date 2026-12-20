import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
noncomputable section
open Polynomial Set
namespace EHP
def realRootCountIn (p : ℝ[X]) (S : Set ℝ) : ℕ := by
  classical
  exact (p.roots.toFinset.filter (fun x => x ∈ S)).card
theorem real_root_count_in_le_derivative (p : ℝ[X]) (S : Set ℝ)
    (hS : OrdConnected S) :
    realRootCountIn p S ≤ realRootCountIn p.derivative S + 1 := by
  classical
  by_cases hd : p.derivative = 0
  · rw [eq_C_of_derivative_eq_zero hd]
    simp [realRootCountIn]
  have hp : p ≠ 0 := ne_of_apply_ne derivative (by simpa using hd)
  unfold realRootCountIn
  apply Finset.card_le_of_interleaved
  intro x hx y hy hxy _
  obtain ⟨hxr,hxS⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyr,hyS⟩ := Finset.mem_filter.mp hy
  have hx0 : p.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxr)
  have hy0 : p.eval y = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hyr)
  obtain ⟨z,hz,hzd⟩ := exists_deriv_eq_zero hxy p.continuousOn (hx0.trans hy0.symm)
  refine ⟨z,Finset.mem_filter.mpr ⟨?_,hS.out hxS hyS ⟨hz.1.le,hz.2.le⟩⟩,hz⟩
  rwa [Multiset.mem_toFinset,mem_roots hd,IsRoot,← p.deriv]
theorem real_root_count_in_le_iterated_derivative (p : ℝ[X]) (S : Set ℝ)
    (hS : OrdConnected S) (k : ℕ) :
    realRootCountIn p S ≤ realRootCountIn (derivative^[k] p) S + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := real_root_count_in_le_derivative (derivative^[k] p) S hS
    rw [Function.iterate_succ_apply']
    omega
theorem real_root_count_partition (p : ℝ[X]) (a b : ℝ) (hab : a ≤ b) :
    realRootCountIn p (Iio a) + realRootCountIn p (Icc a b) +
      realRootCountIn p (Ioi b) = p.roots.toFinset.card := by
  classical
  simp only [realRootCountIn,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [mem_Iio,mem_Icc,mem_Ioi]
  by_cases hxa : x < a
  · have hmid : ¬ (a ≤ x ∧ x ≤ b) := fun hh => (not_le.mpr hxa) hh.1
    have hxb : ¬ b < x := not_lt.mpr (hxa.le.trans hab)
    simp [hxa,hmid,hxb]
  · by_cases hxb : b < x
    · have hmid : ¬ (a ≤ x ∧ x ≤ b) := fun hh => (not_le.mpr hxb) hh.2
      simp [hxa,hmid,hxb]
    · have hmid : a ≤ x ∧ x ≤ b := ⟨le_of_not_gt hxa,le_of_not_gt hxb⟩
      simp [hxa,hmid,hxb]
theorem real_root_count_in_degree_bound (p : ℝ[X]) (S : Set ℝ) :
    realRootCountIn p S ≤ p.natDegree := by
  classical
  exact (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans p.card_roots')
theorem real_root_count_middle_lower_bound (p : ℝ[X]) (k n : ℕ)
    (hdeg : p.natDegree ≤ n) (hk : k ≤ n) (a b : ℝ) (hab : a ≤ b) :
    realRootCountIn (derivative^[k] p) (Icc a b) + p.roots.toFinset.card ≤
      realRootCountIn p (Icc a b) + n + k := by
  have hleft := real_root_count_in_le_iterated_derivative p (Iio a) ordConnected_Iio k
  have hright := real_root_count_in_le_iterated_derivative p (Ioi b) ordConnected_Ioi k
  have hp := real_root_count_partition p a b hab
  have hd := real_root_count_partition (derivative^[k] p) a b hab
  have hdegree : (derivative^[k] p).natDegree ≤ n-k :=
    (natDegree_iterate_derivative p k).trans (Nat.sub_le_sub_right hdeg k)
  have htotal : (derivative^[k] p).roots.toFinset.card ≤ n-k :=
    ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans hdegree
  omega
end EHP
