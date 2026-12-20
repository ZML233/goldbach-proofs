import Conjectures.Erdos.P114.M0108
import Conjectures.Erdos.P114.M0128
import Mathlib.Algebra.Polynomial.Coeff
noncomputable section
open Polynomial Finset
namespace EHP
def labeledPolynomial {m : ℕ} (ξ : Fin m → ℂ) : ℂ[X] := ∏ j, (X-C (ξ j))
theorem labeledPolynomial_monic {m : ℕ} (ξ : Fin m → ℂ) : (labeledPolynomial ξ).Monic :=
  monic_prod_X_sub_C ξ univ
theorem labeledPolynomial_degree {m : ℕ} (ξ : Fin m → ℂ) : (labeledPolynomial ξ).natDegree=m := by
  simp [labeledPolynomial]
theorem labeledPolynomial_ofMultiset {m : ℕ} (ξ : Fin m → ℂ) :
    labeledPolynomial ξ = ofMultiset (List.ofFn ξ : Multiset ℂ) := by
  simp only [labeledPolynomial,ofMultiset_apply,Multiset.map_coe,List.map_ofFn,
    Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
theorem labeledPolynomial_roots {m : ℕ} (ξ : Fin m → ℂ) :
    (labeledPolynomial ξ).roots=(List.ofFn ξ : Multiset ℂ) := by
  rw [labeledPolynomial_ofMultiset,roots_ofMultiset]
theorem labeledPolynomial_of_enumeration (P : ℂ[X]) (hP : P.Monic) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) : labeledPolynomial ξ=P := by
  rw [labeledPolynomial_ofMultiset,hξ]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
def peelBinomial (m k d : ℕ) : ℤ :=
  (if d=0 then 0 else (k.choose (d-1):ℤ))-(m:ℤ)*(k.choose d:ℤ)
theorem coeff_peeled_monomial (a : ℂ) (m k d : ℕ) :
    (((X-C ((m:ℂ)*a))*(X+C a)^k).coeff d) =
      (peelBinomial m k d:ℂ)*a^(k+1-d) := by
  cases d with
  | zero =>
    simp [sub_mul,coeff_X_add_C_pow,peelBinomial,pow_succ]
    ring
  | succ d =>
    simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_X_add_C_pow,peelBinomial,
      Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul]
    by_cases hd : d+1≤k
    · rw [show k+1-(d+1)=k-d by omega,show k-d=(k-(d+1))+1 by omega,pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k<d+1),Nat.cast_zero]
      rw [show k+1-(d+1)=k-d by omega]
      ring
theorem peelBinomial_zero {m k d : ℕ} (h : k+1<d) : peelBinomial m k d=0 := by
  simp [peelBinomial,show d≠0 by omega,Nat.choose_eq_zero_of_lt (by omega : k<d-1),
    Nat.choose_eq_zero_of_lt (by omega : k<d)]
theorem labeledPolynomial_remove {m : ℕ} (hm : 0<m) (ξ : Fin (m+1) → ℂ) (i : Fin (m+1)) :
    let a := ξ i/(m:ℂ)
    let J := labeledPolynomial (fun j => ξ (i.succAbove j)+a)
    labeledPolynomial ξ=(X-C ((m:ℂ)*a))*J.comp (X+C a) := by
  dsimp only
  have hm' : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  change (∏ j, (X-C (ξ j))) = _
  rw [Fin.prod_univ_succAbove (fun j => (X-C (ξ j))) i,
    show (m:ℂ)*(ξ i/(m:ℂ))=ξ i by field_simp]
  unfold labeledPolynomial
  rw [Polynomial.prod_comp]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [sub_comp,X_comp,C_comp,map_add]
  ring
theorem coeff_peeled_polynomial (J : ℂ[X]) (m : ℕ) (hd : J.natDegree=m) (a : ℂ) (d : ℕ) :
    (((X-C ((m:ℂ)*a))*J.comp (X+C a)).coeff d) =
      ∑ q∈range (m+1), J.coeff (m-q)*(peelBinomial m (m-q) d:ℂ)*a^(m-q+1-d) := by
  have hsum : J=∑ q∈range (m+1), C (J.coeff (m-q))*X^(m-q) := by
    apply (J.as_sum_range_C_mul_X_pow' (n:=m+1) (by omega)).trans
    simpa only [Nat.add_sub_cancel] using
      (sum_range_reflect (fun q => C (J.coeff q)*X^q) (m+1)).symm
  conv_lhs => rw [hsum]
  rw [Polynomial.sum_comp,mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro q _
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_left_comm,coeff_C_mul,coeff_peeled_monomial]
  ring
end EHP
