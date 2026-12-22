import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

abbrev F := RatFunc ℚ
abbrev inc : ℚ[X] →+* F := algebraMap ℚ[X] F
abbrev u0 : F := inc X

lemma inc_inj : Function.Injective inc := RatFunc.algebraMap_injective ℚ
lemma u0_ne : u0 ≠ 0 := fun e => X_ne_zero (inc_inj (e.trans (map_zero inc).symm))

/-- A specified value at zero, witnessed by some expression regular there. -/
def AtZero (z : F) (a : ℚ) : Prop :=
  ∃ P Q : ℚ[X], Q.eval 0 ≠ 0 ∧ P.eval 0 = a * Q.eval 0 ∧ z * inc Q = inc P

namespace AtZero

variable {z w : F} {a b : ℚ}

lemma unique (h : AtZero z a) (g : AtZero z b) : a = b := by
  obtain ⟨P,Q,q,x,y⟩ := h
  obtain ⟨U,V,v,m,n⟩ := g
  have e : P * V = U * Q := by
    apply inc_inj
    rw [map_mul,map_mul,← y,← n]
    ring
  have k := congrArg (eval (0:ℚ)) e
  rw [eval_mul,eval_mul,x,m,mul_assoc,mul_assoc,mul_comm (Q.eval 0)] at k
  exact mul_right_cancel₀ (mul_ne_zero v q) k

lemma poly (P : ℚ[X]) : AtZero (inc P) (P.eval 0) := by
  exact ⟨P,1,by simp,by simp,by simp⟩

lemma zero : AtZero 0 0 := by simpa using poly 0
lemma one : AtZero 1 1 := by simpa using poly 1
lemma param : AtZero u0 0 := by simpa [u0] using poly X

lemma ne (h : AtZero z a) (ha : a ≠ 0) : z ≠ 0 :=
  fun e => ha (h.unique (e.symm ▸ zero))

lemma add (h : AtZero z a) (g : AtZero w b) : AtZero (z+w) (a+b) := by
  obtain ⟨P,Q,q,x,y⟩ := h
  obtain ⟨U,V,v,m,n⟩ := g
  refine ⟨P*V+U*Q,Q*V,by rw [eval_mul]; exact mul_ne_zero q v,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,x,m]
    ring
  rw [map_add,map_mul,map_mul,map_mul,← y,← n]
  ring

lemma mul (h : AtZero z a) (g : AtZero w b) : AtZero (z*w) (a*b) := by
  obtain ⟨P,Q,q,x,y⟩ := h
  obtain ⟨U,V,v,m,n⟩ := g
  refine ⟨P*U,Q*V,by rw [eval_mul]; exact mul_ne_zero q v,?_,?_⟩
  · rw [eval_mul,eval_mul,x,m]
    ring
  rw [map_mul,map_mul,← y,← n]
  ring

lemma neg (h : AtZero z a) : AtZero (-z) (-a) := by
  obtain ⟨P,Q,q,x,y⟩ := h
  exact ⟨-P,Q,q,by rw [eval_neg,x,neg_mul],by rw [neg_mul,y,map_neg]⟩

lemma sub (h : AtZero z a) (g : AtZero w b) : AtZero (z-w) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma inv (h : AtZero z a) (ha : a ≠ 0) : AtZero z⁻¹ a⁻¹ := by
  have hn := h.ne ha
  obtain ⟨P,Q,q,x,y⟩ := h
  exact ⟨Q,P,by rw [x]; exact mul_ne_zero ha q,by rw [x,inv_mul_cancel_left₀ ha],
    by rw [← y,inv_mul_cancel_left₀ hn]⟩

lemma div (h : AtZero z a) (g : AtZero w b) (hb : b ≠ 0) : AtZero (z/w) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv hb)

lemma pow (h : AtZero z a) (m : ℕ) : AtZero (z^m) (a^m) := by
  induction m with
  | zero => simpa using one
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma power {m : ℕ} (hm : 0 < m) : AtZero (u0^m) 0 := by
  simpa [zero_pow hm.ne'] using param.pow m

lemma delta {m : ℕ} (hm : 0 < m) : AtZero (1-u0^m) 1 := by
  simpa using one.sub (power hm)

end AtZero

end FourHub
