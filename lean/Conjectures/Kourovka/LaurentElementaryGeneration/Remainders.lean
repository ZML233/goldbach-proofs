import Conjectures.Kourovka.LaurentElementaryGeneration.First
import Conjectures.Kourovka.LaurentElementaryGeneration.BoundedDef

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ} {m n : ℕ}

lemma First.shift (f : First (n+1) A) (h : Bad A B) (b : B.natDegree ≤ n) :
    ∃ (k : ℤ) (R : Poly), X*B = C k*A+R ∧ Bad A R ∧ R.natDegree ≤ n := by
  obtain ⟨k,g,d,z⟩ := f.trim h.mulX (le_X b)
  exact ⟨k,X*B-C k*A,by ring,g,deg_down d z⟩

lemma First.shift_iterate (f : First (n+1) A) (h : Bad A B) (b : B.natDegree ≤ n)
    (i : ℕ) : ∃ Q R : Poly, B * X^i = A*Q+R ∧ Bad A R ∧ R.natDegree ≤ n := by
  induction i with
  | zero => exact ⟨0,B,by simp,h,b⟩
  | succ i ih =>
    obtain ⟨Q,R,w,g,l⟩ := ih
    obtain ⟨k,W,u,t,d⟩ := f.shift g l
    refine ⟨X*Q+C k,W,?_,t,d⟩
    rw [pow_succ,← mul_assoc,w]
    linear_combination u

lemma First.bounded (f : First (n+1) A) (h : Bad A B) (b : B.natDegree ≤ n) :
    Bounded A B := by
  refine ⟨n,?_⟩
  intro P
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨U,V,e,d⟩ := hp
    obtain ⟨W,T,v,l⟩ := hq
    refine ⟨U+W,V+T,?_,le_sum d l⟩
    rw [mul_add,e,v]
    ring
  | monomial i z =>
    obtain ⟨Q,R,w,_,d⟩ := f.shift_iterate h b i
    refine ⟨C z*Q,C z*R,?_,(natDegree_C_mul_le _ _).trans d⟩
    rw [← C_mul_X_pow_eq_monomial,mul_left_comm,w]
    ring

lemma First.second_ne (f : First (n+1) A) (h : Bad A B) (b : B.natDegree ≤ n)
    (t : Tight (n+1)) : B ≠ 0 := by
  intro e
  obtain ⟨c,U,V,y,g⟩ := h.bezout t (by omega) f.low (by omega)
  rw [e,zero_mul,add_zero] at g
  have d := natDegree_le_of_dvd (show A ∣ C c from ⟨U,g.symm⟩) (C_ne_zero.mpr y)
  rw [degree_from f.low f.pos.ne',natDegree_C] at d
  omega

end Reduction
end LaurentSteps
