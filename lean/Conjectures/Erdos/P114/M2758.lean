import Conjectures.Erdos.P114.M0451
noncomputable section
open Polynomial Finset
namespace EHP
def secondSourceWeight (n : ℕ) (q v : ℕ → ℂ) (j : ℕ) : ℂ :=
  (1/2) * ((if j≤n then (1/2)*(v (j+1)*((j:ℂ)+1)) else 0) +
    ((∑ i∈range (j+1), q i *
      (((1/2)*(q (j-i+2)*(((j-i:ℕ):ℂ)+2))) * (((j-i:ℕ):ℂ)+1))) +
     (∑ i∈range (j+1), ((1/2)*(q (i+1)*((i:ℂ)+1))) *
      ((1/2)*(q (j-i+1)*(((j-i:ℕ):ℂ)+1))))))
theorem sourceSqrtCoefficient_two_coeff (n : ℕ) (Q : ℂ → ℂ[X]) (v : ℕ → ℂ)
    (h : ∀ k≤n+1, HasDerivAt (fun t => (Q t).coeff k) (v k) 0) (j : ℕ) :
    (sourceSqrtCoefficient n Q 2).coeff j = secondSourceWeight n (Q 0).coeff v j := by
  let B (t : ℂ) := C (1/2 : ℂ) * (Q t).derivative
  have eB : sourceSqrtJet n Q 1 = B := by
    funext t
    simp [sourceSqrtJet,polynomialFamilyDeriv,sourceSqrtTransport,B]
  have hB (t : ℂ) (i : ℕ) :
      (B t).coeff i = (1/2)*((Q t).coeff (i+1)*((i:ℂ)+1)) := by
    dsimp only [B]
    rw [coeff_C_mul,coeff_derivative]
  have hb : (polynomialFamilyDeriv n B 0).coeff j =
      if j≤n then (1/2)*(v (j+1)*((j:ℂ)+1)) else 0 := by
    rw [polynomialFamilyDeriv_coeff]
    split_ifs with hj
    · simp only [hB]
      exact (((h (j+1) (by omega)).mul_const ((j:ℂ)+1)).const_mul (1/2:ℂ)).deriv
    · rfl
  change (C ((2:ℕ).factorial:ℂ)⁻¹ *
    (polynomialFamilyDeriv (n*1) (sourceSqrtJet n Q 1) 0 +
      sourceSqrtTransport (Q 0) (sourceSqrtJet n Q 1 0))).coeff j = _
  rw [eB,Nat.mul_one,coeff_C_mul,coeff_add,hb,sourceSqrtTransport,coeff_add,
    coeff_mul (Q 0) _,coeff_mul (C (1/2:ℂ) * (Q 0).derivative) _]
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_C_mul,coeff_derivative,hB]
  simp only [secondSourceWeight,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_one,
    Nat.cast_add,Nat.cast_ofNat,Nat.reduceAdd,mul_one,Nat.succ_eq_add_one,
    show ∀ x : ℂ, x+1+1=x+2 from fun x => by ring]
  norm_num
end EHP
