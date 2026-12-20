import Conjectures.Erdos.P114.M0120
import Conjectures.Erdos.P114.M0121
noncomputable section
open Polynomial Complex Set
namespace EHP
def cubicNormalPolynomial (ζ b : ℂ) : ℂ[X] :=
  X^3-C (3*ζ^2)*X+C b
theorem cubicNormalPolynomial_normalization (ζ b : ℂ) :
    (cubicNormalPolynomial ζ b).Monic ∧
    (cubicNormalPolynomial ζ b).natDegree=3 ∧
    IsCentered (cubicNormalPolynomial ζ b) := by
  have hlow : (C (-(3*ζ^2))*X+C b : ℂ[X]).degree<3 := by
    apply (degree_add_le _ _).trans_lt
    exact max_lt_iff.mpr ⟨(degree_C_mul_X_le _).trans_lt (by norm_num),
      degree_C_le.trans_lt (by norm_num)⟩
  have he : cubicNormalPolynomial ζ b=X^3+(C (-(3*ζ^2))*X+C b) := by
    simp only [cubicNormalPolynomial,map_neg]
    ring
  have hd : (cubicNormalPolynomial ζ b).natDegree=3 := by
    rw [he,natDegree_add_eq_left_of_degree_lt (by simpa using hlow),natDegree_X_pow]
  refine ⟨?_,hd,?_⟩
  · rw [he]
    exact (monic_X_pow 3).add_of_left (by simpa using hlow)
  · unfold IsCentered
    rw [hd]
    simp only [cubicNormalPolynomial,coeff_add,coeff_sub,
      coeff_X_pow,coeff_C_mul_X,coeff_C]
    norm_num
theorem centered_cubic_expansion (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=3) (hc : IsCentered p) :
    p=X^3+C (p.coeff 1)*X+C (p.coeff 0) := by
  have h3 : p.coeff 3=1 := by simpa only [hd] using hp.coeff_natDegree
  have h2 : p.coeff 2=0 := by simpa only [IsCentered,hd] using hc
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree<4 by omega)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
    pow_one,h3,h2,map_one,map_zero,one_mul,zero_mul,add_zero]
  ring
theorem centered_cubic_normal_form (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=3) (hc : IsCentered p) :
    ∃ ζ : ℂ, p=cubicNormalPolynomial ζ (p.coeff 0) := by
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-p.coeff 1/3) (by norm_num : 0<(2:ℕ))
  refine ⟨ζ,?_⟩
  rw [cubicNormalPolynomial,hζ]
  conv_lhs => rw [centered_cubic_expansion p hp hd hc]
  apply Polynomial.funext
  intro z
  simp only [eval_sub,eval_add,eval_C,eval_mul,eval_X,eval_pow]
  ring
theorem cubicNormalPolynomial_eval (ζ b z : ℂ) :
    (cubicNormalPolynomial ζ b).eval z=z^3-3*ζ^2*z+b := by
  simp [cubicNormalPolynomial]
theorem cubicNormalPolynomial_derivative (ζ b : ℂ) :
    (cubicNormalPolynomial ζ b).derivative=C 3*(X-C ζ)*(X+C ζ) := by
  simp only [cubicNormalPolynomial,derivative_add,derivative_sub,derivative_C_mul,
    derivative_X_pow,derivative_X,derivative_C,mul_one,add_zero]
  norm_num
  apply Polynomial.funext
  intro z
  simp
  ring
theorem cubicNormalPolynomial_critical_points (ζ b z : ℂ) :
    IsCriticalPoint (cubicNormalPolynomial ζ b) z ↔ z=ζ ∨ z= -ζ := by
  rw [IsCriticalPoint,cubicNormalPolynomial_derivative]
  simp only [eval_mul,eval_C,eval_sub,eval_add,eval_X,mul_eq_zero,
    OfNat.ofNat_ne_zero,false_or,sub_eq_zero,add_eq_zero_iff_eq_neg]
theorem cubicNormalPolynomial_critical_values (ζ b : ℂ) :
    criticalValues (cubicNormalPolynomial ζ b)={b-2*ζ^3,b+2*ζ^3} := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases (cubicNormalPolynomial_critical_points ζ b z).mp hz with rfl | rfl
    · simp only [cubicNormalPolynomial_eval,Set.mem_insert_iff,Set.mem_singleton_iff]
      left
      ring
    · simp only [cubicNormalPolynomial_eval,Set.mem_insert_iff,Set.mem_singleton_iff]
      right
      ring
  · intro hv
    rcases (show v=b-2*ζ^3 ∨ v=b+2*ζ^3 from hv) with rfl | rfl
    · refine ⟨ζ,(cubicNormalPolynomial_critical_points ζ b ζ).mpr (Or.inl rfl),?_⟩
      change (cubicNormalPolynomial ζ b).eval ζ=b-2*ζ^3
      rw [cubicNormalPolynomial_eval]
      ring
    · refine ⟨-ζ,(cubicNormalPolynomial_critical_points ζ b (-ζ)).mpr (Or.inr rfl),?_⟩
      change (cubicNormalPolynomial ζ b).eval (-ζ)=b+2*ζ^3
      rw [cubicNormalPolynomial_eval]
      ring
theorem cubic_joukowski_identity (ζ b u : ℂ) (hu : u≠0) :
    (cubicNormalPolynomial ζ b).eval (ζ*(u+u⁻¹)) =
      b+ζ^3*(u^3+u⁻¹^3) := by
  rw [cubicNormalPolynomial_eval]
  field_simp
  ring
theorem cubic_chebyshev_identity (ζ b z : ℂ) :
    (cubicNormalPolynomial ζ b).eval (2*ζ*z)=b+2*ζ^3*(4*z^3-3*z) := by
  rw [cubicNormalPolynomial_eval]
  ring
theorem cubic_unit_critical_relations (ζ b : ℂ)
    (hm : ‖b-2*ζ^3‖=1) (hp : ‖b+2*ζ^3‖=1) :
    ‖b‖^2+‖2*ζ^3‖^2=1 ∧ (b*star (2*ζ^3)).re=0 := by
  let d := 2*ζ^3
  have hm' := congrArg (fun x : ℝ => x^2) hm
  have hp' := congrArg (fun x : ℝ => x^2) hp
  change ‖b-d‖^2=1^2 at hm'
  change ‖b+d‖^2=1^2 at hp'
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,
    one_pow] at hm' hp'
  constructor
  · change ‖b‖^2+‖d‖^2=1
    simp only [Complex.sq_norm,Complex.normSq_apply]
    nlinarith
  · change (b*star d).re=0
    simp only [mul_re,Complex.star_def,conj_re,conj_im]
    nlinarith
end EHP
