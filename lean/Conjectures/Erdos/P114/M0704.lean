import Conjectures.Erdos.P114.M0702
import Conjectures.Erdos.P114.M0689
import Conjectures.Erdos.P114.M0694
import Conjectures.Erdos.P114.M0296
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP.Certificates
private theorem radius_band_exists (n m : ℕ) (old after : Array ℕ)
    (line sample gain : ℚ) (bands : List DescentRadiusBand) (lo : ℚ) (x : ℝ)
    (hstart : lo<1) (hlo : (lo:ℝ)≤x) (hend : x≤1)
    (hcover : descentRadiusCover n m old after line sample gain lo bands=true) :
    ∃ (b : DescentRadiusBand) (lower : ℚ), b.valid n m old after line sample gain lower ∧
      (lower:ℝ)≤x ∧ x≤(b.upper:ℝ) := by
  induction bands generalizing lo with
  | nil =>
    simp only [descentRadiusCover,decide_eq_true_eq] at hcover
    exact ((not_le_of_gt hstart) hcover).elim
  | cons b bs ih =>
    simp only [descentRadiusCover,Bool.and_eq_true,decide_eq_true_eq] at hcover
    by_cases hx : x≤(b.upper:ℝ)
    · exact ⟨b,lo,hcover.1,hlo,hx⟩
    · have h := (lt_of_not_ge hx).trans_le hend
      exact ih b.upper (by exact_mod_cast h) (le_of_lt (lt_of_not_ge hx)) hcover.2
private theorem propagate_of_energy (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) (hlinepos : 0<line) (hk : 2≤s.k) (hkn : s.k+3≤n) (hmax : n-s.k≤17)
    (he : 0≤s.sample) (hg : 0<s.gain) (hgain : s.gain≤samplingFactorLower s.k)
    (hsize : s.after.size=n-s.k+1)
    (hcover : descentRadiusCover n (n-s.k) old s.after line s.sample s.gain 0 s.bands=true)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤(line:ℝ))
    (energy : ∀ ξ : Fin (monicIteratedDerivative F s.k).natDegree → ℂ,
      (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F s.k).roots →
      ∀ R : ℝ, 0≤R → (∀ j, ‖ξ j‖≤R) →
      sampledEnergyFactor s.k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
        affineLineDeficit F v₀ u+R*(s.sample:ℝ))
    (hold : CoefficientsWithin F n old) : CoefficientsWithin F n s.after := by
  let m := n-s.k
  let G := monicIteratedDerivative F s.k
  have hm : 3≤m := by dsimp [m]; omega
  have hG := monicIteratedDerivative_monic F hF s.k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc s.k (by omega)
  have hdeg : G.natDegree=m := (monicIteratedDerivative_natDegree F hF s.k (by omega)).trans (by rw [hd])
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration G
  obtain ⟨i,hM,hfin,hsharp,_⟩ := finite_derivative_root_radius F hF hc s.k (by omega)
    (by omega) ξ hξ v₀ u hu
  let R := ‖ξ i‖
  let U := weightedRootEnergy ξ (fun _ => 1)
  have hR₀ : 0≤R := norm_nonneg _
  have hpair : (913/500:ℝ)≤2*equalPairConstant := by linarith only [equalPairConstant_gt]
  have hFactor := ((Rat.cast_le (K:=ℝ)).mpr hgain).trans (samplingFactorLower_le s.k hk)
  have hsamp := energy ξ hξ R hR₀ hM
  have hl := (Rat.cast_pos (K:=ℝ)).mpr hlinepos
  have he' := (Rat.cast_nonneg (K:=ℝ)).mpr he
  have hg' := (Rat.cast_pos (K:=ℝ)).mpr hg
  have hbudget : (s.gain:ℝ)*U.toReal ≤ (line:ℝ)+(s.sample:ℝ)*R :=
    ((mul_le_mul_of_nonneg_right hFactor ENNReal.toReal_nonneg).trans hsamp).trans
      ((add_le_add hline (le_refl (R*(s.sample:ℝ)))).trans_eq (by ring))
  let A := ((line:ℝ)+(s.sample:ℝ)*R)/((913/500:ℝ)*(s.gain:ℝ))
  have hA : 0<A := by dsimp only [A]; positivity
  have hid : (913/500:ℝ)*(s.gain:ℝ)*A=(line:ℝ)+(s.sample:ℝ)*R := by
    dsimp only [A]
    field_simp
  have hscale : U.toReal≤(913/500:ℝ)*A := by
    apply (mul_le_mul_iff_of_pos_left hg').mp
    linarith only [hbudget,hid]
  have hrA : R≤A := by
    change 2*equalPairConstant*R≤U.toReal at hsharp
    linarith only [(mul_le_mul_of_nonneg_right hpair hR₀).trans hsharp,hscale]
  have hU : U≤ENNReal.ofReal (2*equalPairConstant*A) := by
    rw [←ENNReal.ofReal_toReal (show U≠⊤ from hfin.ne)]
    exact ENNReal.ofReal_le_ofReal (hscale.trans (mul_le_mul_of_nonneg_right hpair hA.le))
  obtain ⟨b,lo,hb,hstart,hend⟩ := radius_band_exists n m old s.after line s.sample s.gain
    s.bands 0 (R/A) (by decide) (by simpa only [Rat.cast_zero] using div_nonneg hR₀ hA.le)
    ((div_le_one hA).mpr hrA) hcover
  obtain ⟨hlo,horder,_,hshare,hshare',hrem,hsc,halloc,hchoice,hafter⟩ := hb
  have hstart' := (le_div_iff₀ hA).mp hstart
  have hend' := (div_le_iff₀ hA).mp hend
  have hcenter : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hnew (j : ℕ) (hj : j≤m) : ‖G.coeff (m-j)‖≤(b.coefficient m j lo:ℝ)*A^j := by
    have hh := b.bound_labeled (m:=G.natDegree) (by omega) (by omega) ξ hcenter i A hA hU
      lo hstart' hend' (hlo.trans horder) hshare hshare' hrem (by rwa [hdeg]) j (by omega)
    rwa [labeledPolynomial_of_enumeration G hG ξ hξ,hdeg] at hh
  have hprev (j : ℕ) (hj : 0<j) (hjm : j≤m) (hknown : j<old.size) :
      ‖G.coeff (m-j)‖≤(descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ) := by
    have hh := hold j hj hknown
    rw [descent_derivative_ratio F n s.k j hd (by omega) hjm] at hh
    apply (le_div_iff₀ (descent_choose_ratio_pos n m j (Nat.sub_le _ _) hjm)).mpr
    simpa only [mul_comm] using hh
  have hAS := b.bound_scale n m old lo line s.sample s.gain hl he'
    (Rat.cast_pos.mpr hsc) G hG hdeg (ξ i) (root_enumeration_eval_eq_zero G ξ hξ i)
    A hA hstart' hend' hid.le (fun j _ => hnew j) hprev hchoice
  intro j hj hjend
  have hjm : j≤m := by rw [hsize] at hjend; exact Nat.le_of_lt_succ hjend
  by_cases hone : j=1
  · subst j
    rw [show F.coeff (n-1)=0 by simpa only [IsCentered,hd] using hc,norm_zero]
    unfold descentEntry
    positivity
  have hj₂ : 2≤j := by omega
  have hfinal := hafter ⟨j-2,by omega⟩
  dsimp only at hfinal
  rw [Nat.sub_add_cancel hj₂] at hfinal
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr hfinal)
  have hc₀ : 0≤(b.coefficient m j lo:ℝ) := by
    by_contra! hneg
    exact (not_lt_of_ge ((norm_nonneg _).trans (hnew j hjm)))
      (mul_neg_of_neg_of_pos hneg (pow_pos hA j))
  have hfresh : ‖F.coeff (n-j)‖≤(descentChooseRatio n m j:ℝ)*(b.coefficient m j lo:ℝ)*(b.scale:ℝ)^j := by
    rw [descent_derivative_ratio F n s.k j hd (by omega) hjm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hnew j hjm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAS j) hc₀))
      (descent_choose_ratio_pos n m j (Nat.sub_le _ _) hjm).le
  unfold DescentRadiusBand.nextCap
  split_ifs with hjold
  · rw [Rat.cast_min]
    exact le_min (hold j hj hjold) (by push_cast; exact hfresh)
  · push_cast
    exact hfresh
theorem ConditionalDescentStep.propagate (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) (hlinepos : 0<line) (hv : s.valid n old line)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤(line:ℝ))
    (hold : CoefficientsWithin F n old) : CoefficientsWithin F n s.after := by
  obtain ⟨hk,hkn,hmax,he,hg,hsin,hcos,herr,hgain,hsize,hcover⟩ := hv
  refine propagate_of_energy s n old line hlinepos hk (by omega) hmax he hg hgain hsize
    hcover F hF hd hc v₀ u hu hline ?_ hold
  intro ξ hξ R hR hM
  rcases herr with h|h
  · exact conditional_derivative_energy_budget F hF hc n s.k hd hk (by omega) ξ hξ
      R hR hM v₀ u hu s.sample hsin hcos h
  · exact radial_derivative_energy_budget F hF hc n s.k hd (by omega) ξ hξ
      R hR hM v₀ u hu (descentRadialRowAt n s.k) s.sample h
theorem ConditionalDescentStep.propagate_radial (s : ConditionalDescentStep) (n : ℕ)
    (old : Array ℕ) (line : ℚ) (hlinepos : 0<line) (r : RadialSamplingRow)
    (hv : s.radialCheck n old line r)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤(line:ℝ))
    (hold : CoefficientsWithin F n old) : CoefficientsWithin F n s.after := by
  obtain ⟨hk,hkn,hmax,he,hg,hr,hgain,hsize,hcover⟩ := hv
  refine propagate_of_energy s n old line hlinepos hk hkn hmax he hg hgain hsize hcover
    F hF hd hc v₀ u hu hline ?_ hold
  intro ξ hξ R hR hM
  exact radial_derivative_energy_budget F hF hc n s.k hd (by omega) ξ hξ
    R hR hM v₀ u hu r s.sample hr
end EHP.Certificates
