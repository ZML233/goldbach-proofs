import Conjectures.Erdos.P114.M0040
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
noncomputable section
open Polynomial Finset
namespace EHP
theorem elementaryPolynomial_natDegree {α K : Type*} [CommSemiring K] [Nontrivial K]
    (s:Finset α) (a:α→K) : (elementaryPolynomial s a).natDegree≤s.card := by
  unfold elementaryPolynomial
  apply (natDegree_prod_le _ _).trans
  calc
    _≤∑ _i∈s,1 := Finset.sum_le_sum fun i _ =>
      (natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by simp)))
    _=_ := by simp
theorem elementary_product_expansion {α K : Type*} [CommSemiring K] [Nontrivial K]
    (s:Finset α) (a:α→K) (t:K) :
    (∏ i∈s,(1+a i*t))=∑ j∈range (s.card+1), elementaryCoeff s a j*t^j := by
  have h := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (elementaryPolynomial_natDegree s a)) t
  simpa only [elementaryPolynomial,elementaryCoeff,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X] using h
theorem elementary_homogeneous_expansion {α K : Type*} [Field K]
    (s:Finset α) (a:α→K) (x y:K) (hx:x≠0) :
    (∏ i∈s,(x+a i*y))=∑ j∈range (s.card+1), elementaryCoeff s a j*x^(s.card-j)*y^j := by
  classical
  calc
    _=x^s.card*(∏ i∈s,(1+a i*(y/x))) := by
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp
    _=x^s.card*(∑ j∈range (s.card+1),elementaryCoeff s a j*(y/x)^j) := by
      rw [elementary_product_expansion]
    _=_ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j≤s.card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [div_pow,← Nat.sub_add_cancel hj',pow_add]
      field_simp
      simp only [Nat.add_sub_cancel]; ring
end EHP
