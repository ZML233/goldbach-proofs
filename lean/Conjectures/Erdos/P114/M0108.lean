import Conjectures.Erdos.P114.M0083
import Conjectures.Erdos.P114.M0082
import Mathlib.Algebra.Polynomial.Splits
noncomputable section
open Polynomial Finset Set
namespace EHP
theorem monic_root_elementary_expansion (p:ℂ[X]) (hp:p.Monic)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots) :
    p=∑ j∈range (p.natDegree+1), C ((-1:ℂ)^j*elementaryCoeff univ ξ j)*X^(p.natDegree-j) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
  intro z hz
  have hz0 : z≠0 := hz
  change p.eval z=_
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  have he := elementary_homogeneous_expansion (univ:Finset (Fin p.natDegree)) ξ z (-1) hz0
  simp only [card_univ,Fintype.card_fin,mul_neg_one,← sub_eq_add_neg] at he
  rw [he]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intros
  ring
theorem monic_root_elementary_coeff (p:ℂ[X]) (hp:p.Monic)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots)
    (j:ℕ) (hj:j≤p.natDegree) :
    p.coeff (p.natDegree-j)=(-1:ℂ)^j*elementaryCoeff univ ξ j := by
  have he := congrArg (fun Q:ℂ[X] => Q.coeff (p.natDegree-j))
    (monic_root_elementary_expansion p hp ξ hξ)
  rw [he]
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp
  · intro b hb hbj
    have hb' := mem_range.mp hb
    have hne : p.natDegree-j≠p.natDegree-b := by omega
    simp [hne]
theorem monic_coefficient_root_mean_bound (p:ℂ[X]) (hp:p.Monic) (hn:0<p.natDegree)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots)
    (j:ℕ) (hj:j≤p.natDegree) :
    ‖p.coeff (p.natDegree-j)‖≤(p.natDegree.choose j:ℝ)*
      ((∑ i,‖ξ i‖)/(p.natDegree:ℝ))^j := by
  rw [monic_root_elementary_coeff p hp ξ hξ j hj]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact elementaryCoeff_norm_mean_bound hn ξ j hj _ le_rfl
end EHP
