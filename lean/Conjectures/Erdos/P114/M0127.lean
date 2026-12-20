import Conjectures.Erdos.P114.M0108
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Basic
noncomputable section
open Complex Polynomial Finset
namespace EHP
private theorem finite_amgm_product {m : ℕ} (hm : 0<m) (a : Fin m → ℝ) (ha : ∀ i, 0≤a i) :
    (∏ i, a i)≤((∑ i, a i)/(m:ℝ))^m := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) a (fun _ _ => zero_le_one)
    (by simpa using hmR) (fun i _ => ha i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hn : 0≤∏ i, a i := Finset.prod_nonneg (fun i _ => ha i)
  simpa only [Real.rpow_inv_natCast_pow hn hm.ne'] using pow_le_pow_left₀ (Real.rpow_nonneg hn _) h m
theorem centered_sum_squared_distances {m : ℕ} (ξ : Fin m → ℂ) (hc : ∑ i, ξ i=0) (z : ℂ) :
    (∑ i, ‖z-ξ i‖^2)=(m:ℝ)*‖z‖^2+∑ i, ‖ξ i‖^2 := by
  simp only [norm_sub_sq_real,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,
    ←inner_sum,hc,inner_zero_right,mul_zero,sub_zero]
theorem finite_monic_root_disk_growth (G : ℂ[X]) (hG : G.Monic) (hm : 0<G.natDegree)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots) (hc : ∑ i, ξ i=0)
    (v S P₂ : ℝ) (_hv : 0≤v) (hS : (∑ i, ‖ξ i‖)≤S) (hP : (∑ i, ‖ξ i‖^2)≤P₂)
    (B : ℕ → ℝ) (hB : ∀ i, i≤G.natDegree → ‖G.coeff (G.natDegree-i)‖≤B i)
    (z : ℂ) (hz : ‖z‖≤v) :
    ‖G.eval z‖≤min (∑ i∈range (G.natDegree+1), B i*v^(G.natDegree-i))
      (min ((v+S/(G.natDegree:ℝ))^G.natDegree)
        ((Real.sqrt (v^2+P₂/(G.natDegree:ℝ)))^G.natDegree)) := by
  classical
  let m := G.natDegree
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hprod : ‖G.eval z‖=∏ i, ‖z-ξ i‖ := by
    rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hG,←hξ]
    simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply,norm_prod]
  have hs' : (∑ i, ‖z-ξ i‖)≤(m:ℝ)*v+S := by
    calc
      _ ≤ ∑ i, (v+‖ξ i‖) := sum_le_sum (fun i _ => (norm_sub_le _ _).trans (add_le_add hz le_rfl))
      _ ≤ _ := by simpa [Finset.sum_add_distrib,m] using add_le_add_right hS ((m:ℝ)*v)
  have hp' : (∑ i, ‖z-ξ i‖^2)≤(m:ℝ)*v^2+P₂ := by
    rw [centered_sum_squared_distances ξ hc]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hmR.le) hP
  have sqmean : 0≤v^2+P₂/(m:ℝ) := by
    have hpos : 0≤P₂ := (Finset.sum_nonneg (fun i _ => sq_nonneg ‖ξ i‖)).trans hP
    positivity
  refine le_min ?_ (le_min ?_ ?_)
  · have he := Polynomial.eval_eq_sum_range' (p:=G) (Nat.lt_succ_self G.natDegree) z
    rw [he,←Finset.sum_range_reflect]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i≤G.natDegree := by simpa only [mem_range,Nat.lt_succ_iff] using hi
    simp only [norm_mul,norm_pow]
    exact mul_le_mul (hB i hi') (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB i hi'))
  · rw [hprod]
    apply (finite_amgm_product hm _ (fun i => norm_nonneg _)).trans
    apply pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) hmR.le)
    apply (div_le_iff₀ hmR).mpr
    change (∑ i, ‖z-ξ i‖)≤(v+S/(m:ℝ))*(m:ℝ)
    simpa only [add_mul,div_mul_cancel₀ _ hmR.ne',mul_comm v] using hs'
  · rw [hprod]
    apply (sq_le_sq₀ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      (pow_nonneg (Real.sqrt_nonneg _) _)).mp
    rw [←Finset.prod_pow,←pow_mul,mul_comm m 2,pow_mul,Real.sq_sqrt sqmean]
    apply (finite_amgm_product hm _ (fun i => sq_nonneg ‖z-ξ i‖)).trans
    apply pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) hmR.le)
    apply (div_le_iff₀ hmR).mpr
    simpa only [add_mul,div_mul_cancel₀ _ hmR.ne',mul_comm (v^2)] using hp'
end EHP
