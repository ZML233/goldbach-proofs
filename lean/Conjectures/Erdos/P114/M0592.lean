import Conjectures.Erdos.P114.M0588
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace EHP
private theorem across_subsets_sum {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset (Fin m)) (hs : s.Nonempty) (ht : sᶜ.Nonempty) (v : Fin m → V) :
    (∑ i ∈ s, ∑ j ∈ sᶜ, (((sᶜ.card:ℝ)⁻¹) • v i + ((s.card:ℝ)⁻¹) • v j)) = ∑ i, v i := by
  have havg (b : Finset (Fin m)) (hb : b.Nonempty) (x : V) :
      (∑ _j ∈ b, (b.card:ℝ)⁻¹ • x) = x := by
    rw [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀,one_smul]
    exact_mod_cast (Finset.card_pos.mpr hb).ne'
  simp_rw [Finset.sum_add_distrib,havg sᶜ ht]
  rw [Finset.sum_comm (s:=s) (t:=sᶜ)]
  simp_rw [havg s hs]
  exact s.sum_add_sum_compl v
private theorem across_subsets_defect {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty)
    (ht : sᶜ.Nonempty) (ξ : Fin m → ℂ) (z : ℂ) :
    (∑ i ∈ s, ∑ j ∈ sᶜ, weightedRootDefect (![ξ i,ξ j] : Fin 2 → ℂ)
      (![(sᶜ.card:ℝ)⁻¹,(s.card:ℝ)⁻¹] : Fin 2 → ℝ) z) ≤ weightedRootDefect ξ (fun _ => 1) z := by
  let v (i : Fin m) := 1/(z-ξ i)
  let a := (sᶜ.card:ℝ)⁻¹
  let b := (s.card:ℝ)⁻¹
  have hn : ‖∑ i, v i‖ ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, ‖a • v i+b • v j‖ := by
    rw [←across_subsets_sum s hs ht v]
    exact (norm_sum_le s _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le sᶜ _))
  have hr := across_subsets_sum s hs ht (fun i => ‖v i‖)
  change (∑ i ∈ s, ∑ j ∈ sᶜ, (a*‖v i‖+b*‖v j‖)) = _ at hr
  simp only [weightedRootDefect,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    one_mul,one_smul]
  change (∑ i ∈ s, ∑ j ∈ sᶜ, (a*‖v i‖+b*‖v j‖-‖a • v i+b • v j‖))≤_
  simp_rw [Finset.sum_sub_distrib]
  rw [hr]
  exact sub_le_sub_left hn _
theorem marked_root_energy_lower {m : ℕ} (s : Finset (Fin m))
    (hs : s.Nonempty) (ht : sᶜ.Nonempty) (ξ : Fin m → ℂ) :
    ENNReal.ofReal ((2*equalPairConstant/(m:ℝ))*(∑ i ∈ s, ∑ j ∈ sᶜ, ‖ξ i-ξ j‖)) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  let a := (sᶜ.card:ℝ)⁻¹
  let b := (s.card:ℝ)⁻¹
  let w : Fin 2 → ℝ := ![a,b]
  let D (i j : Fin m) (z : ℂ) := weightedRootDefect (![ξ i,ξ j] : Fin 2 → ℂ) w z
  have ht₀ : (0:ℝ)<sᶜ.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hs₀ : (0:ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have ha : 0<a := inv_pos.mpr ht₀
  have hb : 0<b := inv_pos.mpr hs₀
  have hm : (sᶜ.card:ℝ)+(s.card:ℝ)=m := by exact_mod_cast s.card_compl_add_card.trans (Fintype.card_fin m)
  have hm₀ : 0<(m:ℝ) := by linarith only [hm,ht₀,hs₀]
  have hw (k : Fin 2) : 0≤w k := by fin_cases k <;> simp [w,ha.le,hb.le]
  have hpos (i j : Fin m) (z : ℂ) : 0≤D i j z := weightedRootDefect_nonneg _ w hw z
  have hcoef : a*b/(a+b)=1/(m:ℝ) := by
    dsimp only [a,b]
    field_simp [hs₀.ne',ht₀.ne',hm₀.ne',(add_pos ht₀ hs₀).ne']
    linarith only [hm]
  let C := 2*equalPairConstant/(m:ℝ)
  have hC : 0≤C := div_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg) hm₀.le
  have hpair (i j : Fin m) : ENNReal.ofReal (C*‖ξ i-ξ j‖)≤
      weightedRootEnergy (![ξ i,ξ j] : Fin 2 → ℂ) w := by
    have h := sharp_two_atom_root_energy a b ha hb (ξ i) (ξ j)
    simpa only [hcoef,mul_one_div,C,w] using h
  have hM (i j : Fin m) : Measurable (fun z => ENNReal.ofReal (D i j z)) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ _)
  have hE : (∑ i ∈ s, ∑ j ∈ sᶜ, weightedRootEnergy (![ξ i,ξ j] : Fin 2 → ℂ) w) =
      (ENNReal.ofReal Real.pi)⁻¹*∫⁻ z : ℂ, ∑ i ∈ s, ∑ j ∈ sᶜ, ENNReal.ofReal (D i j z) := by
    rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hM i j))]
    simp_rw [lintegral_finsetSum _ (fun j _ => hM _ j),Finset.mul_sum]
    rfl
  have hpt (z : ℂ) : (∑ i ∈ s, ∑ j ∈ sᶜ, ENNReal.ofReal (D i j z)) ≤
      ENNReal.ofReal (weightedRootDefect ξ (fun _ => 1) z) := by
    simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => hpos _ j z)]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hpos i j z))]
    exact ENNReal.ofReal_le_ofReal (across_subsets_defect s hs ht ξ z)
  change ENNReal.ofReal (C*_ )≤_
  calc
    _ = ∑ i ∈ s, ∑ j ∈ sᶜ, ENNReal.ofReal (C*‖ξ i-ξ j‖) := by
      simp_rw [Finset.mul_sum]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
        (fun j _ => mul_nonneg hC (norm_nonneg _)))]
      exact Finset.sum_congr rfl (fun i _ => ENNReal.ofReal_sum_of_nonneg
        (fun j _ => mul_nonneg hC (norm_nonneg (ξ i-ξ j))))
    _ ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, weightedRootEnergy (![ξ i,ξ j] : Fin 2 → ℂ) w :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
    _ ≤ _ := by rw [hE]; unfold weightedRootEnergy; gcongr; exact hpt _
theorem centered_root_sharp_radius {m : ℕ} (hm : 2≤m) (ξ : Fin m → ℂ)
    (hc : ∑ j, ξ j=0) (i : Fin m) :
    ENNReal.ofReal (2*equalPairConstant*‖ξ i‖) ≤ weightedRootEnergy ξ (fun _ => 1) := by
  let s : Finset (Fin m) := {i}
  have hs : s.Nonempty := Finset.singleton_nonempty i
  have ht : sᶜ.Nonempty := Finset.card_pos.mp (by simp [s,Finset.card_compl]; omega)
  have h := marked_root_energy_lower s hs ht ξ
  have hsum := s.sum_add_sum_compl (fun j => ‖ξ i-ξ j‖)
  simp only [s,Finset.sum_singleton,sub_self,norm_zero,zero_add] at hsum h
  rw [hsum] at h
  have hr := norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => ξ i-ξ j)
  have hr' : (m:ℝ)*‖ξ i‖≤∑ j, ‖ξ i-ξ j‖ := by simpa [Finset.sum_sub_distrib,hc,norm_smul] using hr
  have hmpos : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hC : 0≤2*equalPairConstant/(m:ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg) hmpos.le
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2*equalPairConstant/(m:ℝ))*((m:ℝ)*‖ξ i‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' hC
end EHP
