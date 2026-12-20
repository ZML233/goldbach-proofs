import Conjectures.Erdos.P114.M0108
import Conjectures.Erdos.P114.M0104
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
noncomputable section
open Finset Polynomial
namespace EHP
theorem monic_newton_coefficient_bound (G : ℂ[X]) (hG : G.Monic)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (k : ℕ) (hk : k≤G.natDegree) :
    (k:ℝ)*‖G.coeff (G.natDegree-k)‖ ≤
      ∑ j∈range k, ‖G.coeff (G.natDegree-j)‖*‖∑ i, ξ i^(k-j)‖ := by
  classical
  have he (j : ℕ) (hj : j≤G.natDegree) : ‖G.coeff (G.natDegree-j)‖=‖G.roots.esymm j‖ := by
    rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits G) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hG.leadingCoeff,one_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hn := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.mul_esymm_eq_sum (Fin G.natDegree) ℂ k)
  simp only [map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Fin.univ_val_map,hξ,MvPolynomial.psum,MvPolynomial.aeval_X] at hn
  rw [he k hk]
  calc
    (k:ℝ)*‖G.roots.esymm k‖ = ‖(k:ℂ)*G.roots.esymm k‖ := by simp
    _ = ‖∑ a∈(antidiagonal k).filter (fun a : ℕ×ℕ => a.1<k),
        (-1:ℂ)^a.1*G.roots.esymm a.1*(∑ i, ξ i^a.2)‖ := by
      rw [hn,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    _ ≤ ∑ a∈(antidiagonal k).filter (fun a : ℕ×ℕ => a.1<k),
        ‖G.roots.esymm a.1‖*‖∑ i, ξ i^a.2‖ := by
      apply (norm_sum_le _ _).trans_eq
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    _ = _ := by
      rw [Finset.sum_filter,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
      simp only [lt_irrefl,ite_false,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (mem_range.mp hj),he j ((mem_range.mp hj).le.trans hk)]
theorem centered_monic_coefficient_majorant (G : ℂ[X]) (hG : G.Monic) (hc : IsCentered G)
    (hm : 0<G.natDegree) (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (S : ℝ) (hs : ∑ i, ‖ξ i‖≤S) (P B : ℕ → ℝ)
    (hP : ∀ h, 1≤h → h≤G.natDegree → ‖∑ i, ξ i^h‖≤P h)
    (h₀ : 1≤B 0) (h₁ : 0≤B 1)
    (hB : ∀ j, 2≤j → j≤G.natDegree →
      min ((G.natDegree.choose j:ℝ)*(S/(G.natDegree:ℝ))^j)
        ((∑ l∈range j, B l*P (j-l))/(j:ℝ)) ≤ B j) :
    ∀ j, j≤G.natDegree → ‖G.coeff (G.natDegree-j)‖≤B j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hj₀ : j=0
    · subst j
      simpa [G.coeff_natDegree,hG.leadingCoeff] using h₀
    by_cases hj₁ : j=1
    · subst j
      rw [show G.coeff (G.natDegree-1)=0 from hc,norm_zero]
      exact h₁
    have hj₂ : 2≤j := by omega
    apply le_trans _ (hB j hj₂ hj)
    refine le_min ?_ ?_
    · apply (monic_coefficient_root_mean_bound G hG hm ξ hξ j hj).trans
      have hnn : 0≤∑ i, ‖ξ i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
      gcongr
    · apply (le_div_iff₀ (by positivity : (0:ℝ)<j)).mpr
      rw [mul_comm]
      apply (monic_newton_coefficient_bound G hG ξ hξ j hj).trans
      apply Finset.sum_le_sum
      intro l hl
      have hlj := mem_range.mp hl
      have hleft := ih l hlj (hlj.le.trans hj)
      exact mul_le_mul hleft (hP (j-l) (by omega) ((Nat.sub_le _ _).trans hj))
        (norm_nonneg _) ((norm_nonneg _).trans hleft)
end EHP
