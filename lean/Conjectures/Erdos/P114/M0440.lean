import Conjectures.Erdos.P114.M0145
import Conjectures.Erdos.P114.M0427
noncomputable section
open Finset Polynomial
namespace EHP
def descendingCoeff (P : ℂ[X]) (m j : ℕ) : ℂ :=
  if j≤m then P.coeff (m-j) else 0
private theorem descendingCoeff_eq_esymm (P : ℂ[X]) (hp : P.Monic)
    (m : ℕ) (hd : P.natDegree=m) (j : ℕ) :
    descendingCoeff P m j = (-1:ℂ)^j * P.roots.esymm j := by
  by_cases hj : j≤m
  · subst m
    rw [descendingCoeff,ite_eq_left hj,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hp.leadingCoeff,one_mul]
  · have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
    rw [descendingCoeff,ite_eq_right hj,Multiset.esymm_of_card_lt (by omega : P.roots.card<j),mul_zero]
theorem signed_root_power_sum (P : ℂ[X]) (hp : P.Monic) (m : ℕ) (hd : P.natDegree=m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (k : ℕ) (hk : 0<k) :
    (∑ i, ξ i^k) = -(k:ℂ)*descendingCoeff P m k -
      ∑ j∈range (k-1), descendingCoeff P m (j+1)*(∑ i, ξ i^(k-(j+1))) := by
  classical
  have h := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
  simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,Fin.univ_val_map,hξ,MvPolynomial.aeval_X] at h
  rw [h]
  have hlead : (-1:ℂ)^(k+1)*k*P.roots.esymm k= -(k:ℂ)*descendingCoeff P m k := by
    rw [descendingCoeff_eq_esymm P hp m hd k,pow_succ]
    ring
  rw [hlead]
  congr 1
  simp only [sum_filter,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Set.mem_Ioo,lt_irrefl,and_false,ite_false,add_zero]
  conv_lhs => rw [show k=(k-1)+1 by omega,sum_range_succ']
  simp only [lt_irrefl,false_and,ite_false,add_zero,Nat.sub_add_cancel (by omega : 1≤k)]
  apply sum_congr rfl
  intro j hj
  have hpos : 0<j+1 := by omega
  have hlt : j+1<k := by have := mem_range.mp hj; omega
  simp only [hpos,hlt,and_self,ite_true,descendingCoeff_eq_esymm P hp m hd]
def criticalNewtonCoeff (p : ℂ[X]) (n k : ℕ) : ℂ :=
  ((n-k:ℕ):ℂ)/(n:ℂ)*p.coeff (n-k)
theorem descendingCoeff_monic_derivative (p : ℂ[X]) (n : ℕ) (hn : 0<n)
    (hd : p.natDegree=n) (k : ℕ) :
    descendingCoeff (monicIteratedDerivative p 1) (n-1) k = criticalNewtonCoeff p n k := by
  by_cases hk : k≤n-1
  · simp only [descendingCoeff,ite_eq_left hk,criticalNewtonCoeff,monicIteratedDerivative,hd,
      Nat.descFactorial_one,Function.iterate_one,coeff_C_mul,coeff_derivative,
      ←Nat.cast_succ,show (n-1-k).succ=n-k by omega,show n-1-k+1=n-k by omega,div_eq_mul_inv]
    ring
  · simp [descendingCoeff,hk,criticalNewtonCoeff,Nat.sub_eq_zero_of_le (by omega : n≤k)]
end EHP
