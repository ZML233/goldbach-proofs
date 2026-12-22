import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

variable {R : Type} [CommRing R]

/-- Two polynomials agree below level k and the coefficient of their
difference at that level is the specified increment d. -/
structure Step (k : ℕ) (f g : R[X]) (a d : R) : Prop where
  left : f.eval 0 = a
  right : g.eval 0 = a
  diff : ∃ t : R[X], f - g = X^k * t ∧ t.eval 0 = d

namespace Step
variable {k : ℕ} {f g u w : R[X]} {a b c d : R}

theorem same (k : ℕ) (f : R[X]) (h : f.eval 0 = a) : Step k f f a 0 :=
  ⟨h,h,0,by simp,by simp⟩

theorem const (k : ℕ) (a : R) : Step k (C a) (C a) a 0 := same k _ eval_C

theorem add (h : Step k f g a c) (q : Step k u w b d) :
    Step k (f+u) (g+w) (a+b) (c+d) := by
  refine ⟨by rw [eval_add,h.left,q.left],by rw [eval_add,h.right,q.right],?_⟩
  obtain ⟨t,e,ht⟩ := h.diff
  obtain ⟨s,l,hs⟩ := q.diff
  exact ⟨t+s,by rw [mul_add,← e,← l]; ring,by rw [eval_add,ht,hs]⟩

theorem mul (h : Step k f g a c) (q : Step k u w b d) :
    Step k (f*u) (g*w) (a*b) (c*b+a*d) := by
  refine ⟨by rw [eval_mul,h.left,q.left],by rw [eval_mul,h.right,q.right],?_⟩
  obtain ⟨t,e,ht⟩ := h.diff
  obtain ⟨s,l,hs⟩ := q.diff
  refine ⟨t*u+g*s,?_,by rw [eval_add,eval_mul,eval_mul,ht,hs,q.left,h.right]⟩
  calc
    _ = (f-g)*u + g*(u-w) := by ring
    _ = _ := by rw [e,l]; ring

theorem byConst (h : Step k f g a c) (x : R) :
    Step k (f*C x) (g*C x) (a*x) (c*x) := by
  simpa using h.mul (const k x)

theorem inc_eq (h : Step k f g a c) : (f-g).coeff k = c := by
  obtain ⟨t,e,ht⟩ := h.diff
  rw [e,← ht,← coeff_zero_eq_eval_zero]
  simpa using coeff_X_pow_mul t k 0

theorem of_power (k i : ℕ) (p : 0 < i) (h : k ≤ i) (u : R[X]) (a : R) (ha : u.eval 0 = a) :
    Step k (X^i * u) 0 0 (if i=k then a else 0) := by
  refine ⟨by rw [eval_mul,eval_pow,eval_X,zero_pow p.ne',zero_mul],by simp,?_⟩
  refine ⟨X^(i-k) * u,by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h,sub_zero],?_⟩
  rcases h.eq_or_lt with e|e
  · subst i; simp [ha]
  rw [eval_mul,eval_pow,eval_X,zero_pow (show i-k ≠ 0 by omega),ite_eq_right e.ne',zero_mul]

end Step
end FourHub
