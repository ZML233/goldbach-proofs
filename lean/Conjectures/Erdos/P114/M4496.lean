import Conjectures.Erdos.P114.M0510
import Conjectures.Erdos.P114.M0582
import Conjectures.Erdos.P114.M0104
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem sum_offdiagonal_vectors {m : ℕ} (v : Fin m → ℂ) :
    (∑ i, ∑ j, if i = j then (0 : ℂ) else v i + v j) =
      ((2 * ((m : ℝ) - 1) : ℝ) : ℂ) * ∑ i, v i := by
  have he (i j : Fin m) :
      (if i = j then (0 : ℂ) else v i + v j) =
        (v i + v j) - (if i = j then 2 * v i else 0) := by
    split_ifs with h
    · subst j; ring
    · ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring
theorem sum_offdiagonal_norms {m : ℕ} (v : Fin m → ℂ) :
    (∑ i, ∑ j, ‖if i = j then (0 : ℂ) else v i + v j‖) =
      (∑ i, ∑ j, ‖v i + v j‖) - 2 * ∑ i, ‖v i‖ := by
  have he (i j : Fin m) :
      ‖if i = j then (0 : ℂ) else v i + v j‖ =
        ‖v i + v j‖ - (if i = j then 2 * ‖v i‖ else 0) := by
    split_ifs with h
    · subst j
      rw [norm_zero, ← two_smul ℝ (v i), norm_smul]
      norm_num
    · ring
  simp_rw [he, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
theorem pairwise_triangle_defect {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℂ) :
    (∑ i, ∑ j, (‖v i‖ + ‖v j‖ - ‖v i + v j‖)) ≤
      2 * ((m : ℝ) - 1) * ((∑ i, ‖v i‖) - ‖∑ i, v i‖) := by
  have hn : 0 ≤ 2 * ((m : ℝ) - 1) := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * ((m : ℤ) - 1))
  have h := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => ∑ j, if i = j then (0 : ℂ) else v i + v j)
  have h' : ‖∑ i, ∑ j, if i = j then (0 : ℂ) else v i + v j‖ ≤
      ∑ i, ∑ j, ‖if i = j then (0 : ℂ) else v i + v j‖ := by
    exact h.trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
  rw [sum_offdiagonal_vectors, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hn, sum_offdiagonal_norms] at h'
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  nlinarith
theorem pairwise_root_defect {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) (z : ℂ) :
    (∑ i, ∑ j, weightedRootDefect (![ξ i, ξ j] : Fin 2 → ℂ) (fun _ => 1) z) ≤
      2 * ((m : ℝ) - 1) * weightedRootDefect ξ (fun _ => 1) z := by
  simpa [weightedRootDefect, Fin.sum_univ_two] using
    pairwise_triangle_defect hm (fun i => 1 / (z - ξ i))
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem pairwise_root_energy_scaled {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) :
    ENNReal.ofReal (equalPairConstant * ∑ i, ∑ j, ‖ξ i - ξ j‖) ≤
      ENNReal.ofReal (2 * ((m : ℝ) - 1)) * weightedRootEnergy ξ (fun _ => 1) := by
  have hk : 0 ≤ 2 * ((m : ℝ) - 1) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let f (i j : Fin m) (z : ℂ) :=
    ENNReal.ofReal (weightedRootDefect (![ξ i, ξ j] : Fin 2 → ℂ) (fun _ => 1) z)
  have hf (i j : Fin m) : Measurable (f i j) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ _)
  have hnon (i j : Fin m) (z : ℂ) :
      0 ≤ weightedRootDefect (![ξ i, ξ j] : Fin 2 → ℂ) (fun _ => 1) z :=
    weightedRootDefect_nonneg _ _ (fun _ => by norm_num) z
  have hsum (z : ℂ) : (∑ i, ∑ j, f i j z) ≤
      ENNReal.ofReal (2 * ((m : ℝ) - 1) * weightedRootDefect ξ (fun _ => 1) z) := by
    unfold f
    have he (i : Fin m) : (∑ j, ENNReal.ofReal
        (weightedRootDefect (![ξ i, ξ j] : Fin 2 → ℂ) (fun _ => 1) z)) =
        ENNReal.ofReal (∑ j, weightedRootDefect
          (![ξ i, ξ j] : Fin 2 → ℂ) (fun _ => 1) z) :=
      (ENNReal.ofReal_sum_of_nonneg (fun j _ => hnon i j z)).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hnon i j z))]
    exact ENNReal.ofReal_le_ofReal (pairwise_root_defect hm ξ z)
  have hsumeq : (∑ i, ∑ j, weightedRootEnergy (![ξ i, ξ j] : Fin 2 → ℂ) (fun _ => 1)) =
      ENNReal.ofReal (equalPairConstant * ∑ i, ∑ j, ‖ξ i - ξ j‖) := by
    simp_rw [equal_pair_root_energy]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg equalPairConstant_nonneg (norm_nonneg _)))]
    congr 1
    funext i
    exact (ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      mul_nonneg equalPairConstant_nonneg (norm_nonneg _))).symm
  rw [← hsumeq]
  calc
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ∑ i, ∑ j, f i j z := by
      rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
      simp_rw [lintegral_finsetSum _ (fun j _ => hf _ j), Finset.mul_sum]
      rfl
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ,
        ENNReal.ofReal (2 * ((m : ℝ) - 1) * weightedRootDefect ξ (fun _ => 1) z) := by
      gcongr
      exact hsum _
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hk]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      unfold weightedRootEnergy
      ring
theorem centered_pair_distance_sum {m : ℕ} (ξ : Fin m → ℂ)
    (hc : ∑ j, ξ j = 0) :
    (m : ℝ) * ∑ i, ‖ξ i‖ ≤ ∑ i, ∑ j, ‖ξ i - ξ j‖ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => ξ i - ξ j)
  simpa [Finset.sum_sub_distrib, hc, norm_smul] using h
theorem centered_root_energy_scaled {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ)
    (hc : ∑ j, ξ j = 0) :
    ENNReal.ofReal (equalPairConstant * (m : ℝ) * ∑ i, ‖ξ i‖) ≤
      ENNReal.ofReal (2 * ((m : ℝ) - 1)) * weightedRootEnergy ξ (fun _ => 1) := by
  apply le_trans _ (pairwise_root_energy_scaled hm ξ)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (centered_pair_distance_sum ξ hc) equalPairConstant_nonneg
theorem centered_root_energy_lower {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hc : ∑ j, ξ j = 0) :
    ENNReal.ofReal (equalPairConstant * (m : ℝ) / (2*((m : ℝ)-1)) * ∑ i, ‖ξ i‖) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < 2*((m : ℝ)-1) := by linarith
  have he : equalPairConstant * (m : ℝ) / (2*((m : ℝ)-1)) * ∑ i, ‖ξ i‖ =
      (equalPairConstant * (m : ℝ) * ∑ i, ‖ξ i‖)/(2*((m : ℝ)-1)) := by ring
  rw [he, ENNReal.ofReal_div_of_pos hk]
  apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hk))
    ENNReal.ofReal_ne_top).mpr
  simpa only [mul_comm] using centered_root_energy_scaled (by omega) ξ hc
theorem centered_polynomial_angular_root_bound (P : ℂ[X]) (hp : P.Monic)
    (hn : 0 < P.natDegree) (hc : IsCentered P)
    (ξ : Fin P.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    ENNReal.ofReal (equalPairConstant * (P.natDegree : ℝ) * ∑ j, ‖ξ j‖) ≤
      ENNReal.ofReal (2 * ((P.natDegree : ℝ) - 1)) *
        ((ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
            ENNReal.ofReal (affineLineDeficit P 0 (Complex.exp ((φ : ℂ)*Complex.I)))) := by
  rw [angular_mean_eq_weightedRootEnergy P hp hn ξ hξ]
  apply centered_root_energy_scaled hn ξ
  have h := (isCentered_iff_sum_roots P hp hn).mp hc
  rw [← hξ] at h
  simpa only [Multiset.sum_coe, List.sum_ofFn] using h
end EHP
end
end
