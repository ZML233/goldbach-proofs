import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic
noncomputable section
open Polynomial Finset
namespace EHP
def elementaryPolynomial {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) : K[X] :=
  ∏ i∈s, (1+C (a i)*X)
def elementaryCoeff {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) (k : ℕ) : K :=
  (elementaryPolynomial s a).coeff k
theorem elementaryPolynomial_insert {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (i : α) (hi : i∉s) :
    elementaryPolynomial (insert i s) a=(1+C (a i)*X)*elementaryPolynomial s a := by
  exact Finset.prod_insert hi
theorem elementaryCoeff_empty {α K : Type*} [CommSemiring K] (a : α→K) (k : ℕ) :
    elementaryCoeff ∅ a k=if k=0 then 1 else 0 := by
  simp [elementaryCoeff,elementaryPolynomial,coeff_one]
theorem elementaryCoeff_zero {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) :
    elementaryCoeff s a 0=1 := by
  classical
  simp [elementaryCoeff,elementaryPolynomial,coeff_zero_prod]
theorem elementaryCoeff_insert_succ {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (i : α) (hi : i∉s) (k : ℕ) :
    elementaryCoeff (insert i s) a (k+1)=elementaryCoeff s a (k+1)+a i*elementaryCoeff s a k := by
  unfold elementaryCoeff
  rw [elementaryPolynomial_insert s a i hi,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul]
  simp only [coeff_X_mul]
theorem elementaryCoeff_nonneg {α : Type*} (s : Finset α) (a : α→ℝ)
    (ha : ∀ i∈s,0≤a i) (k : ℕ) : 0≤elementaryCoeff s a k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => rw [elementaryCoeff_empty]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    cases k with
    | zero => rw [elementaryCoeff_zero]; positivity
    | succ k =>
      rw [elementaryCoeff_insert_succ s a i hi]
      exact add_nonneg (ih (fun j hj => ha j (mem_insert_of_mem hj)) _)
        (mul_nonneg (ha i (mem_insert_self _ _)) (ih (fun j hj => ha j (mem_insert_of_mem hj)) _))
theorem elementaryCoeff_norm_le {α : Type*} (s : Finset α) (a : α→ℂ) (k : ℕ) :
    ‖elementaryCoeff s a k‖≤elementaryCoeff s (fun i => ‖a i‖) k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [elementaryCoeff_empty]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    cases k with
    | zero => simp only [elementaryCoeff_zero,norm_one,le_refl]
    | succ k =>
      rw [elementaryCoeff_insert_succ s a i hi,
        elementaryCoeff_insert_succ s (fun j => ‖a j‖) i hi]
      exact (norm_add_le _ _).trans (add_le_add (ih _)
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)))
theorem elementaryPolynomial_derivative {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) :
    (elementaryPolynomial s a).derivative=
      ∑ i∈s, C (a i)*elementaryPolynomial (s.erase i) a := by
  unfold elementaryPolynomial
  rw [derivative_prod_finset]
  simp only [derivative_add,derivative_one,derivative_mul,derivative_C,zero_mul,
    derivative_X,one_mul,zero_add,add_zero,mul_comm]
theorem elementaryCoeff_weighted_erase_sum {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (k : ℕ) :
    ∑ i∈s, a i*elementaryCoeff (s.erase i) a k=(k+1:ℕ)*elementaryCoeff s a (k+1) := by
  have h := congrArg (fun P:K[X] => P.coeff k) (elementaryPolynomial_derivative s a)
  simp only [coeff_derivative,finsetSum_coeff,coeff_C_mul] at h
  simpa only [elementaryCoeff,mul_comm,Nat.cast_add,Nat.cast_one] using h.symm
theorem elementaryCoeff_erase_sum {α K : Type*} [DecidableEq α] [CommRing K]
    (s : Finset α) (a : α→K) (k : ℕ) :
    ∑ i∈s, elementaryCoeff (s.erase i) a k=((s.card:K)-k)*elementaryCoeff s a k := by
  have he (i:α) (hi:i∈s) : elementaryPolynomial s a=
      elementaryPolynomial (s.erase i) a+X*(C (a i)*elementaryPolynomial (s.erase i) a) := by
    have hh := elementaryPolynomial_insert (s.erase i) a i (notMem_erase _ _)
    rw [Finset.insert_erase hi] at hh
    rw [hh]
    ring
  have hp : C (s.card:K)*elementaryPolynomial s a=
      (∑ i∈s,elementaryPolynomial (s.erase i) a)+X*(elementaryPolynomial s a).derivative := by
    calc
      _=∑ i∈s,elementaryPolynomial s a := by simp
      _=∑ i∈s,(elementaryPolynomial (s.erase i) a+X*(C (a i)*elementaryPolynomial (s.erase i) a)) :=
        Finset.sum_congr rfl he
      _=_ := by rw [sum_add_distrib,← mul_sum,elementaryPolynomial_derivative]
  have h := congrArg (fun P:K[X] => P.coeff k) hp
  rw [coeff_C_mul,coeff_add,finsetSum_coeff] at h
  cases k with
  | zero => simpa only [elementaryCoeff,coeff_X_mul_zero,mul_zero,Nat.cast_zero,sub_zero,add_zero] using h.symm
  | succ k =>
    rw [coeff_X_mul,coeff_derivative] at h
    unfold elementaryCoeff
    push_cast at h ⊢
    linear_combination -h
end EHP
