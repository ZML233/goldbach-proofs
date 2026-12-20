import Conjectures.Erdos.P114.M0543
import Conjectures.Erdos.P114.M0546
import Conjectures.Erdos.P114.M0510
import Conjectures.Erdos.P114.M0541
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem unequal_unit_pair_root_energy_lower (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal (2*t/(1+t+Real.sqrt t)) ≤
      weightedRootEnergy (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  have hpoint :
      (∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (t*(Real.sin θ)^2 /
          ((1+t)*Real.cosh y+(1-t)*Real.cos θ))) ≤
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (‖Complex.sinh ((y : ℂ)+(θ : ℂ)*Complex.I)/2‖^2 *
          weightedRootDefect (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ)
            (ellipticMap ((y : ℂ)+(θ : ℂ)*Complex.I))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact ENNReal.ofReal_le_ofReal (elliptic_weighted_density_lower t y θ ht hy hθ)
  have h := (elliptic_double_integral_lower t ht).trans hpoint
  have hs : 2 * ENNReal.ofReal (t*Real.pi/(1+t+Real.sqrt t)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect
        (![0,1] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z) := by
    apply le_trans _ (elliptic_pair_energy_integral_lower t)
    simpa only [mul_comm] using mul_le_mul_left h 2
  have htgt : ENNReal.ofReal (2*t/(1+t+Real.sqrt t)) =
      (ENNReal.ofReal Real.pi)⁻¹ * (2*ENNReal.ofReal (t*Real.pi/(1+t+Real.sqrt t))) := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos,
      show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
    congr 1
    field_simp
  rw [htgt]
  unfold weightedRootEnergy
  simpa only [mul_comm] using mul_le_mul_left hs (ENNReal.ofReal Real.pi)⁻¹
theorem unequal_pair_root_energy_lower (t : ℝ) (ht : 0 < t) (a b : ℂ) :
    ENNReal.ofReal ((2*t/(1+t+Real.sqrt t))*‖a-b‖) ≤
      weightedRootEnergy (![a,b] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
  by_cases hab : a = b
  · subst b
    simp
  · have hd : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have he : (![a,b] : Fin 2 → ℂ) =
        fun j => (b-a)*(![0,1] : Fin 2 → ℂ) j+a := by
      funext j
      fin_cases j <;> simp
    rw [he, weightedRootEnergy_affine _ _ _ _ hd, norm_sub_rev,
      mul_comm (2*t/(1+t+Real.sqrt t)), ENNReal.ofReal_mul (norm_nonneg _)]
    simpa only [mul_comm] using
      mul_le_mul_left (unequal_unit_pair_root_energy_lower t ht) (ENNReal.ofReal ‖b-a‖)
end EHP
end
end
section
noncomputable section
namespace EHP
theorem anchored_triangle_defect {ι : Type*} (s : Finset ι) (v : ι → ℂ) (a b : ℂ) :
    let t : ℝ := (s.card : ℝ)/2
    (∑ j ∈ s, ((t*‖v j‖+‖a‖-‖t • v j+a‖) +
      (t*‖v j‖+‖b‖-‖t • v j+b‖))) ≤
      (s.card : ℝ) * ((∑ j ∈ s, ‖v j‖)+‖a‖+‖b‖-‖(∑ j ∈ s, v j)+a+b‖) := by
  dsimp only
  let t : ℝ := (s.card : ℝ)/2
  have he : (∑ j ∈ s, ((t • v j+a)+(t • v j+b))) =
      (s.card : ℝ) • ((∑ j ∈ s, v j)+a+b) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Complex.real_smul]
    simp only [← Finset.mul_sum]
    dsimp [t]
    push_cast
    ring
  have h : ‖∑ j ∈ s, ((t • v j+a)+(t • v j+b))‖ ≤
      ∑ j ∈ s, (‖t • v j+a‖+‖t • v j+b‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => norm_add_le _ _))
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at h
  change (∑ j ∈ s, ((t*‖v j‖+‖a‖-‖t • v j+a‖) +
    (t*‖v j‖+‖b‖-‖t • v j+b‖))) ≤ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at h ⊢
  dsimp [t] at *
  nlinarith
theorem sum_two_erase {m : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin m → A) (i j : Fin m) (hij : i ≠ j) :
    (∑ k ∈ (Finset.univ.erase i).erase j, f k)+f i+f j = ∑ k, f k := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i := by simp [Ne.symm hij]
  calc
    _ = ((∑ k ∈ (Finset.univ.erase i).erase j, f k)+f j)+f i := by ac_rfl
    _ = _ := by rw [Finset.sum_erase_add _ _ hj,
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
theorem card_two_erase {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = m-2 := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i := by simp [Ne.symm hij]
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  omega
theorem anchored_root_defect {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ)
    (i j : Fin m) (hij : i ≠ j) (z : ℂ) :
    let t : ℝ := ((m : ℝ)-2)/2
    (∑ k ∈ (Finset.univ.erase i).erase j,
      (weightedRootDefect (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z +
       weightedRootDefect (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z)) ≤
      ((m : ℝ)-2)*weightedRootDefect ξ (fun _ => 1) z := by
  dsimp only
  have hs : ((((Finset.univ.erase i).erase j).card : ℕ) : ℝ) = (m : ℝ)-2 := by
    rw [card_two_erase i j hij, Nat.cast_sub (by omega)]
    norm_num
  have h := anchored_triangle_defect ((Finset.univ.erase i).erase j)
    (fun k => 1/(z-ξ k)) (1/(z-ξ i)) (1/(z-ξ j))
  dsimp only at h
  rw [hs, sum_two_erase _ i j hij, sum_two_erase _ i j hij] at h
  simpa only [weightedRootDefect, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, one_smul] using h
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem anchored_root_energy_scaled {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ)
    (i j : Fin m) (hij : i ≠ j) :
    let t : ℝ := ((m : ℝ)-2)/2
    (∑ k ∈ (Finset.univ.erase i).erase j,
      (weightedRootEnergy (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) +
       weightedRootEnergy (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ))) ≤
      ENNReal.ofReal ((m : ℝ)-2)*weightedRootEnergy ξ (fun _ => 1) := by
  dsimp only
  let t : ℝ := ((m : ℝ)-2)/2
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hw (k : Fin 2) : 0 ≤ (![t,1] : Fin 2 → ℝ) k := by fin_cases k <;> simp [ht]
  let s := (Finset.univ.erase i).erase j
  let f (k l : Fin m) (z : ℂ) := weightedRootDefect
    (![ξ k, ξ l] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z
  have hfn (k l : Fin m) (z : ℂ) : 0 ≤ f k l z := weightedRootDefect_nonneg _ _ hw z
  have hfm (k l : Fin m) : Measurable (fun z => ENNReal.ofReal (f k l z)) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ _)
  have hsumM (k : Fin m) : Measurable (fun z =>
      ENNReal.ofReal (f k i z)+ENNReal.ofReal (f k j z)) := by
    simpa only [Pi.add_apply] using! (hfm k i).add (hfm k j)
  have he : (∑ k ∈ s,
      (weightedRootEnergy (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) +
       weightedRootEnergy (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ))) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ,
        ∑ k ∈ s, ENNReal.ofReal (f k i z+f k j z) := by
    simp_rw [ENNReal.ofReal_add (hfn _ _ _) (hfn _ _ _)]
    rw [lintegral_finsetSum _ (fun k _ => hsumM k)]
    simp_rw [lintegral_add_left (hfm _ i), Finset.mul_sum, mul_add]
    rfl
  change (∑ k ∈ s, _) ≤ _
  rw [he]
  calc
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ,
        ENNReal.ofReal (((m : ℝ)-2)*weightedRootDefect ξ (fun _ => 1) z) := by
      gcongr
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => add_nonneg (hfn k i _) (hfn k j _))]
      exact ENNReal.ofReal_le_ofReal (anchored_root_defect hm ξ i j hij _)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by linarith : 0 ≤ (m : ℝ)-2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      unfold weightedRootEnergy
      ring
theorem root_energy_distance_lower {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ)
    (i j : Fin m) :
    let t : ℝ := ((m : ℝ)-2)/2
    ENNReal.ofReal ((2*t/(1+t+Real.sqrt t))*‖ξ i-ξ j‖) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  dsimp only
  by_cases hij : i = j
  · subst j
    simp
  let t : ℝ := ((m : ℝ)-2)/2
  let C : ℝ := 2*t/(1+t+Real.sqrt t)
  let s := (Finset.univ.erase i).erase j
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := by dsimp [t]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : (s.card : ℝ) = (m : ℝ)-2 := by
    dsimp [s]
    rw [card_two_erase i j hij, Nat.cast_sub (by omega)]
    norm_num
  have hpoint (k : Fin m) : ENNReal.ofReal (C*‖ξ i-ξ j‖) ≤
      weightedRootEnergy (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) +
      weightedRootEnergy (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
    have hdist : ‖ξ i-ξ j‖ ≤ ‖ξ k-ξ i‖+‖ξ k-ξ j‖ := by
      calc
        _ = ‖(ξ i-ξ k)+(ξ k-ξ j)‖ := by congr 1; ring
        _ ≤ ‖ξ i-ξ k‖+‖ξ k-ξ j‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev (ξ i) (ξ k)]
    calc
      _ ≤ ENNReal.ofReal (C*(‖ξ k-ξ i‖+‖ξ k-ξ j‖)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdist hC)
      _ = ENNReal.ofReal (C*‖ξ k-ξ i‖)+ENNReal.ofReal (C*‖ξ k-ξ j‖) := by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := add_le_add (unequal_pair_root_energy_lower t ht _ _)
        (unequal_pair_root_energy_lower t ht _ _)
  have hsum := (Finset.sum_le_sum (fun k (_ : k ∈ s) => hpoint k)).trans
    (anchored_root_energy_scaled hm ξ i j hij)
  have he : (∑ _k ∈ s, ENNReal.ofReal (C*‖ξ i-ξ j‖)) =
      ENNReal.ofReal ((m : ℝ)-2)*ENNReal.ofReal (C*‖ξ i-ξ j‖) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← hs]
    simp
  rw [he] at hsum
  have hk : 0 < (m : ℝ)-2 := by linarith
  have h := mul_le_mul_left hsum (ENNReal.ofReal ((m : ℝ)-2))⁻¹
  rw [mul_comm _ (ENNReal.ofReal ((m : ℝ)-2))⁻¹,
    mul_comm _ (ENNReal.ofReal ((m : ℝ)-2))⁻¹,
    ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hk)) ENNReal.ofReal_ne_top,
    one_mul, one_mul] at h
  exact h
theorem polynomial_angular_root_distance_bound (P : ℂ[X]) (hp : P.Monic)
    (hm : 3 ≤ P.natDegree) (ξ : Fin P.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (i j : Fin P.natDegree) :
    let t : ℝ := ((P.natDegree : ℝ)-2)/2
    ENNReal.ofReal ((2*t/(1+t+Real.sqrt t))*‖ξ i-ξ j‖) ≤
      (ENNReal.ofReal Real.pi)⁻¹ *
        ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (affineLineDeficit P 0 (Complex.exp ((φ : ℂ)*Complex.I))) := by
  dsimp only
  rw [angular_mean_eq_weightedRootEnergy P hp (by omega) ξ hξ]
  exact root_energy_distance_lower hm ξ i j
end EHP
end
end
