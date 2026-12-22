import Conjectures.Kourovka.LaurentElementaryGeneration.Common

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

inductive Split : Poly → Prop
  | one : Split 1
  | cons {a b : ℤ} (h : IsCoprime a b) {Q : Poly} (q : Split Q) :
      Split (lin a b * Q)

def box (A B U V : Poly) : Mat F :=
  !![inc A,inc U;inc B,inc V]

def Bad (A B : Poly) : Prop :=
  ∃ U V : Poly, Split (A * V - B * U) ∧ ¬ Gen lines (box A B U V)

variable {A B P Q : Poly} {a b : ℤ}

lemma mul₂ (a b c d e f g h : F) :
    (!![a,b;c,d] : Mat F) * !![e,f;g,h] =
    !![a*e+b*g,a*f+b*h;c*e+d*g,c*f+d*h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma exchange : Gen lines swap := by
  have y := Gen.fixed (S := lines) !![(0:ℤ),1;1,0] (by simp [Matrix.det_fin_two])
  convert y using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swap,liftZ]

lemma upper_int (n : ℤ) : Gen lines (up n) := by
  have y := Gen.fixed (S := lines) !![(1:ℤ),n;0,1] (by simp [Matrix.det_fin_two])
  convert y using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up,liftZ]

lemma upper_sum {x y : F} (a : Gen lines (up x)) (b : Gen lines (up y)) :
    Gen lines (up (x+y)) := by
  simpa [up,mul₂,add_comm] using a.mul b

lemma var_mem : t ∈ lines := ⟨1,0,⟨1,0,by ring⟩,by simp [t,lin]⟩

lemma upper_shift {x : F} (a : Gen lines (up x)) : Gen lines (up (t*x)) := by
  have y := ((Gen.pos var_mem).mul a).mul (Gen.neg var_mem)
  simpa [diag₁,up,mul₂,t_ne] using y

lemma upper (P : Poly) : Gen lines (up (inc P)) := by
  induction P using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add]; exact upper_sum a b
  | monomial i z =>
    rw [← C_mul_X_pow_eq_monomial]
    induction i with
    | zero =>
      rw [pow_zero,mul_one]
      have e : inc (C z) = (z : F) := by
        simp
      rw [e]
      exact upper_int _
    | succ k ih =>
      rw [pow_succ',mul_left_comm,map_mul]
      exact upper_shift ih

lemma lower (P : Poly) : Gen lines (lo (inc P)) := by
  simpa only [up,lo,swap,mul₂,mul_one,one_mul,mul_zero,zero_mul,zero_add,add_zero] using (exchange.mul (upper P)).mul exchange

lemma lin_ne (h : IsCoprime a b) : lin a b ≠ 0 := by
  intro e
  have r := congrArg (fun p : Poly => p.coeff 1) e
  have s := congrArg (fun p : Poly => p.coeff 0) e
  simp [lin] at r s
  rw [s] at r
  simp at r
  obtain ⟨i,j,h⟩ := h
  simp [r,s] at h

lemma lin_mem (h : IsCoprime a b) : inc (lin a b) ∈ lines := ⟨a,b,h,rfl⟩

lemma right_scale {x : F} (g : Gen lines (diag₁ x)) : Gen lines (diag₂ x) := by
  simpa [diag₁,diag₂,swap,mul₂] using (exchange.mul g).mul exchange

lemma diag_pair {x y : F} (h : Gen lines (diag₁ x)) (k : Gen lines (diag₁ y)) :
    Gen lines (diag₁ (x*y)) := by
  simpa [diag₁,mul₂] using h.mul k

lemma product_split (h : Split P) : Gen lines (diag₁ (inc P)) := by
  induction h with
  | one => simpa [diag₁,up] using upper_int 0
  | cons h _ ih =>
    rw [map_mul]
    exact diag_pair (Gen.pos (lin_mem h)) ih

lemma Split.neg (h : Split P) : Split (-P) := by
  simpa [lin] using Split.cons (a := 0) (b := -1) ⟨0,-1,by ring⟩ h

end Reduction
end LaurentSteps
