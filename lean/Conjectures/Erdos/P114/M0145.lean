import Conjectures.Erdos.P114.M0128
noncomputable section
open Polynomial Finset
namespace EHP
theorem monic_root_power_majorant (P : ℂ[X]) (hp : P.Monic) {m : ℕ}
    (hd : P.natDegree=m) (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots)
    (D M : ℕ → ℝ) (L : ℕ) (hD₀ : ∀ j, 0≤D j)
    (hD : ∀ j, 0<j → j≤m → ‖P.coeff (m-j)‖≤D j)
    (hrec : ∀ k, 0<k → k≤L →
      (k:ℝ)*D k + (∑ j ∈ range (k-1), D (j+1)*M (k-(j+1))) ≤ M k) :
    ∀ k, 0<k → k≤L → ‖∑ i, ξ i^k‖ ≤ M k := by
  classical
  have hE (j : ℕ) (hj : 0<j) : ‖P.roots.esymm j‖ ≤ D j := by
    by_cases hjm : j≤m
    · have hh := hD j hj hjm
      rw [←hd] at hjm hh
      rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
        Nat.sub_sub_self hjm,hp.leadingCoeff,one_mul,norm_mul,norm_pow,norm_neg,norm_one,
        one_pow,one_mul] at hh
      exact hh
    · have hc := (IsAlgClosed.splits P).natDegree_eq_card_roots
      rw [Multiset.esymm_of_card_lt (by omega : P.roots.card<j),norm_zero]
      exact hD₀ j
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hL
    have hn := congrArg (fun q => (MvPolynomial.aeval ξ) q)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
    simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,
      MvPolynomial.aeval_esymm_eq_multiset_esymm,Fin.univ_val_map,hξ,MvPolynomial.aeval_X] at hn
    apply le_trans _ (hrec k hk hL)
    rw [hn]
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ ?_
    · simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hE k hk) (by positivity)
    · apply (norm_sum_le _ _).trans
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Finset.sum_filter,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,Set.mem_Ioo,lt_irrefl,
        and_false,ite_false,add_zero]
      conv_lhs => rw [show k=(k-1)+1 by omega,sum_range_succ']
      simp only [lt_irrefl,false_and,ite_false,add_zero]
      apply sum_le_sum
      intro j hj
      have hjk : j+1<k := by have := mem_range.mp hj; omega
      have hjp : 0<j+1 := by omega
      have htid : k-1+1=k := by omega
      simp only [htid,hjp,hjk,and_self,ite_true]
      exact mul_le_mul (hE (j+1) hjp) (ih _ (by omega) (by omega) (by omega))
        (norm_nonneg _) (hD₀ _)
end EHP
