import Conjectures.Kourovka.LaurentElementaryGeneration.Second

noncomputable section
namespace LaurentSteps
open Polynomial Matrix


namespace Reduction

variable {A B P Q : Poly} {a b : ℤ} {m n : ℕ}

variable {s r k i j : ℤ}

lemma evaluate_ratio (A B : Poly) (s : ℤ) :
    ∃ (r k : ℤ) (L : Poly), IsCoprime r k ∧
      C r*B+C k*A = (X-C s)*L := by
  obtain ⟨r,k,e,g⟩ := ratio_at (-A.eval s) (B.eval s)
  have y : X-C s ∣ C r*B+C k*A := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_add,eval_mul,eval_mul,eval_C,eval_C,g]
    ring
  obtain ⟨L,w⟩ := y
  exact ⟨r,k,L,e,w⟩

lemma Choice.ratio_degree (e : Choice n A b B) (f : Main n A)
    (w : C r*B+C k*A = (X-C s)*P) :
    P.natDegree ≤ n ∧ P.coeff n = k := by
  have h := le_sum ((natDegree_C_mul_le r B).trans (e.low.trans (Nat.le_succ n)))
    ((natDegree_C_mul_le k A).trans f.low)
  rw [w] at h
  have d : P.natDegree ≤ n := by
    have r0 : (lin 1 (-s)*P).natDegree ≤ n+1 := by
      simpa [lin,sub_eq_add_neg] using h
    exact Nat.le_of_lt_succ (lin_drop one_ne_zero r0 (Nat.succ_pos n))
  have z := congrArg (fun Q : Poly => Q.coeff (n+1)) w
  simp only [sub_mul,coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,f.top,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le e.low),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le d),mul_zero,mul_one,zero_add,sub_zero] at z
  exact ⟨d,z.symm⟩

lemma Choice.move (e : Choice n A b B) (f : Main n A)
    (w : C r*B+C k*A = (X-C s)*P) (y : IsCoprime i (j*r)) :
    Choice n A (i*b+j*k) (C i*B+C j*P) := by
  obtain ⟨d,u⟩ := e.ratio_degree f w
  refine ⟨?_,le_sum ((natDegree_C_mul_le _ _).trans e.low)
    ((natDegree_C_mul_le _ _).trans d),?_⟩
  · have h := e.bad.transform (primitive_shift y s) (-C (j*k))
    have v : lin i (j*r-i*s)*B- -C (j*k)*A = lin 1 (-s)*(C i*B+C j*P) := by
      simp only [lin,map_mul,map_sub,map_neg,C_1]
      linear_combination C j*w
    rw [v] at h
    exact (h.flip.divide (show IsCoprime 1 (-s) from ⟨1,0,by ring⟩)).flip
  rw [coeff_add,coeff_C_mul,coeff_C_mul,u,e.top]

lemma Choice.adjust {Y : Poly} (e : Choice n A b (C b*Y)) (f : Main n A)
    (v : Best n A b) (s : ℤ) :
    ∃ (r z : ℤ) (W : Poly), IsCoprime r (b*z) ∧ Choice n A b (C b*W) ∧
      (X-C s)*W = (C (1-r*z)*(X-C s)+C (r*r))*Y + C (r*z)*A := by
  obtain ⟨r,k,L,h,w⟩ := evaluate_ratio A (C b*Y) s
  have u : b ∣ k := by
    apply reduce_coeff v.pos h
    intro i j y l
    have q := e.move f w y
    rw [← q.top] at l ⊢
    exact v.least q.bad q.low l
  obtain ⟨z,rfl⟩ := u
  have l : IsCoprime (1-r*z) r := ⟨1,z,by ring⟩
  have a := e.move f w (l.mul_right l)
  rw [show (1-r*z)*b+r*(b*z)=b by ring] at a
  obtain ⟨W,g,_,_⟩ := a.content f v
  rw [g] at a
  refine ⟨r,z,W,h,a,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr v.pos.ne' : (C b : Poly) ≠ 0)
  simp only [map_mul] at w ⊢
  linear_combination -(X-C s)*g - C r*w

end Reduction
end LaurentSteps
