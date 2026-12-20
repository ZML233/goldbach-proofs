import Conjectures.Erdos.P114.M0592
import Conjectures.Erdos.P114.M0527
import Conjectures.Erdos.P114.M0587
import Mathlib.Data.Fin.Tuple.Basic
noncomputable section
open Finset Complex
open scoped ENNReal
namespace EHP
set_option maxHeartbeats 350000 in
theorem peeled_pair_budget {m : ℕ} (hm : 0<m) (ξ : Fin (m+1) → ℂ)
    (i : Fin (m+1)) (b : ℝ) (hb : 0≤b) (hb₁ : b≤1) :
    ENNReal.ofReal ((2*equalPairConstant*(b/(1+(m:ℝ)*b)))*
        (∑ j : Fin m, ‖ξ i-ξ (i.succAbove j)‖)) +
      ENNReal.ofReal (1-b)*weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  classical
  let a := (m:ℝ)⁻¹
  let f (j : Fin m) : Fin 2 → Fin (m+1) := ![i,i.succAbove j]
  let w : Fin 2 → ℝ := ![a,b]
  let v (j : Fin m) := indexWeights (f j) w
  let rest := indexWeights i.succAbove (fun _ => 1-b)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have ha : 0<a := inv_pos.mpr hm'
  have hw (k : Fin 2) : 0≤w k := by fin_cases k <;> simp [w,ha.le,hb]
  have hv (j : Fin m) (k : Fin (m+1)) : 0≤v j k := by
    apply sum_nonneg
    intro l _
    split <;> first | exact hw l | exact le_rfl
  have hrest (k : Fin (m+1)) : 0≤rest k := by
    apply sum_nonneg
    intro _ _
    split <;> first | exact sub_nonneg.mpr hb₁ | exact le_rfl
  have hsum (k : Fin (m+1)) : (∑ j, v j k)+rest k=1 := by
    induction k using i.succAboveCases with
    | x =>
      simp [v,f,w,rest,indexWeights,Fin.sum_univ_two,Fin.ne_succAbove,a,hm'.ne']
    | p j =>
      simp [v,f,w,rest,indexWeights,Fin.sum_univ_two,Fin.succAbove_ne]
  have hcomb : (fun k => (∑ j, v j k)+rest k)=fun _ => 1 := funext hsum
  have hwhole := weightedRootEnergy_add ξ (fun k => ∑ j, v j k) rest
    (fun k => sum_nonneg (fun j _ => hv j k)) hrest
  rw [hcomb] at hwhole
  have hpieces := weightedRootEnergy_finset_sum ξ univ v (fun j _ k => hv j k)
  have hres : weightedRootEnergy ξ rest =
      ENNReal.ofReal (1-b)*weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) := by
    rw [show rest=indexWeights i.succAbove (fun _ => (1-b)*1) by simp [rest],
      weightedRootEnergy_indexWeights,weightedRootEnergy_smul _ _ _ (sub_nonneg.mpr hb₁)]
    rfl
  let c := 2*equalPairConstant*(b/(1+(m:ℝ)*b))
  have hc : 0≤c := mul_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg)
    (div_nonneg hb (by positivity))
  have hpair (j : Fin m) :
      ENNReal.ofReal (c*‖ξ i-ξ (i.succAbove j)‖)≤weightedRootEnergy ξ (v j) := by
    by_cases hzero : b=0
    · simp [c,hzero]
    have hp := sharp_two_atom_root_energy a b ha (lt_of_le_of_ne hb (Ne.symm hzero)) (ξ i) (ξ (i.succAbove j))
    have hcoef : a*b/(a+b)=b/(1+(m:ℝ)*b) := by
      dsimp only [a]
      field_simp [hm'.ne', (add_pos_of_pos_of_nonneg ha hb).ne',
        (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<1) (mul_nonneg hm'.le hb)).ne']
    rw [hcoef] at hp
    have hf : ξ ∘ f j = ![ξ i,ξ (i.succAbove j)] := by funext k; fin_cases k <;> rfl
    simpa only [v,weightedRootEnergy_indexWeights,hf,w,c] using hp
  rw [←hres]
  apply le_trans _ ((add_le_add hpieces (le_refl (weightedRootEnergy ξ rest))).trans hwhole)
  apply add_le_add _ (le_refl (weightedRootEnergy ξ rest))
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hc (norm_nonneg _))]
  exact sum_le_sum (fun j _ => hpair j)
set_option maxHeartbeats 350000 in
theorem centered_peeled_root_energy {m : ℕ} (hm : 0<m) (ξ : Fin (m+1) → ℂ)
    (hc : ∑ j, ξ j=0) (i : Fin (m+1)) (A l b s : ℝ)
    (hA : 0<A) (hx : l*A≤‖ξ i‖) (hb : 0≤b) (hb₁ : b<1) (_hs : 0≤s)
    (hnum : 1≤((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    weightedRootEnergy (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (fun _ => 1) ≤
      ENNReal.ofReal (2*equalPairConstant*(s*A)) := by
  let y (j : Fin m) := ξ (i.succAbove j)
  let U := weightedRootEnergy y (fun _ => 1)
  let k := b/(1+(m:ℝ)*b)
  have hk : 0≤k := by dsimp [k]; positivity
  have hC : 0<2*equalPairConstant := by linarith only [equalPairConstant_gt]
  have hbpos := sub_pos.mpr hb₁
  have hp := (peeled_pair_budget hm ξ i b hb hb₁.le).trans hU
  change ENNReal.ofReal (2*equalPairConstant*k*(∑ j, ‖ξ i-y j‖))+
    ENNReal.ofReal (1-b)*U≤_ at hp
  have hfin : U≠⊤ := by
    intro htop
    rw [htop,ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hbpos)),add_top] at hp
    exact ENNReal.ofReal_ne_top (top_unique hp)
  have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hbpos.le,ENNReal.toReal_ofReal (mul_nonneg hC.le hA.le),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hk) (sum_nonneg (fun j _ => norm_nonneg _)))] at hp'
  have hsum : (∑ j, y j)= -ξ i := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    exact eq_neg_of_add_eq_zero_right hc
  have hid : (∑ j, (ξ i-y j)) = ((m:ℂ)+1)*ξ i := by
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hsum]
    ring
  have hdist := norm_sum_le univ (fun j => ξ i-y j)
  rw [hid,norm_mul,show (m:ℂ)+1=(((m:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(m:ℝ)+1)] at hdist
  have hdist' := (mul_le_mul_of_nonneg_left hx (show 0≤(m:ℝ)+1 by positivity)).trans hdist
  have hlow := mul_le_mul_of_nonneg_left hdist' (mul_nonneg hC.le hk)
  have hnumeric := mul_le_mul_of_nonneg_right hnum (mul_nonneg hC.le hA.le)
  change 1≤((m:ℝ)+1)*k*l+(1-b)*s at hnum
  change 1*(2*equalPairConstant*A)≤(((m:ℝ)+1)*k*l+(1-b)*s)*(2*equalPairConstant*A) at hnumeric
  have hU' : U.toReal≤2*equalPairConstant*(s*A) := by
    apply (mul_le_mul_iff_right₀ hbpos).mp
    linarith only [hp',hlow,hnumeric]
  rw [weightedRootEnergy_translate]
  change U≤_
  rw [←ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hU'
end EHP
