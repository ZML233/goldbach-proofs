import Conjectures.Erdos.P114.M0664
import Conjectures.Erdos.P114.M0657
import Conjectures.Erdos.P114.M4491
import Conjectures.Erdos.P114.M4496
import Conjectures.Erdos.P114.M0587
import Mathlib.Algebra.Order.Floor.Ring
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal
namespace EHP
theorem large_pair_weight_bound (m : ℕ) (hm : 223≤m) :
    (181/100:ℝ)<2*(((m:ℝ)-2)/2)/(1+((m:ℝ)-2)/2+Real.sqrt (((m:ℝ)-2)/2)) := by
  let t : ℝ := ((m:ℝ)-2)/2
  have hmR : (223:ℝ)≤m := by exact_mod_cast hm
  have ht : (221/2:ℝ)≤t := by dsimp only [t]; linarith
  have htp : 0≤t := by linarith
  have hs := Real.sqrt_nonneg t
  have hs2 := Real.sq_sqrt htp
  have hslow : (21/2:ℝ)≤Real.sqrt t := by nlinarith
  change (181/100:ℝ)<2*t/(1+t+Real.sqrt t)
  apply (lt_div_iff₀ (show 0<1+t+Real.sqrt t by positivity)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hslow)
    (show 0≤19*Real.sqrt t+37/2 by positivity)]
theorem centered_large_root_energy_radius {m : ℕ} (hm : 223≤m) (ξ : Fin m → ℂ)
    (hc : ∑ j, ξ j=0) (hfinite : weightedRootEnergy ξ (fun _ => 1)<⊤)
    (i : Fin m) :
    (181/100:ℝ)*‖ξ i‖≤(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  have hmpos : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hdist (j : Fin m) : (181/100:ℝ)*‖ξ i-ξ j‖≤
      (weightedRootEnergy ξ (fun _ => 1)).toReal := by
    have hh := root_energy_distance_lower (by omega : 3≤m) ξ i j
    have hC := large_pair_weight_bound m hm
    have hh' := (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC.le (norm_nonneg (ξ i-ξ j)))).trans hh
    have ht := ENNReal.toReal_mono hfinite.ne hh'
    simpa only [ENNReal.toReal_ofReal (by positivity : 0≤(181/100:ℝ)*‖ξ i-ξ j‖)] using ht
  have hnorm : (m:ℝ)*‖ξ i‖≤∑ j, ‖ξ i-ξ j‖ := by
    have hh := norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => ξ i-ξ j)
    simpa [Finset.sum_sub_distrib,hc,norm_smul] using hh
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hdist j)
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hh : (m:ℝ)*((181/100:ℝ)*‖ξ i‖)≤
      (m:ℝ)*(weightedRootEnergy ξ (fun _ => 1)).toReal := by nlinarith
  exact (mul_le_mul_iff_right₀ hmpos).mp hh
theorem centered_root_energy_sum_bound {m : ℕ} (hm : 2≤m) (ξ : Fin m → ℂ)
    (hc : ∑ j, ξ j=0) (hfinite : weightedRootEnergy ξ (fun _ => 1)<⊤) :
    (913/1000:ℝ)*(∑ j, ‖ξ j‖)≤2*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  have h := centered_root_energy_scaled (by omega : 1≤m) ξ hc
  have hmpos : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have hsum : 0≤∑ j, ‖ξ j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hU := ENNReal.toReal_nonneg (a := weightedRootEnergy ξ (fun _ => 1))
  have hconstant : 0≤equalPairConstant := le_trans (by norm_num) equalPairConstant_gt.le
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne) h
  rw [ENNReal.toReal_ofReal (by positivity : 0≤equalPairConstant*(m:ℝ)*∑ j, ‖ξ j‖),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith : 0≤2*((m:ℝ)-1))] at ht
  have hh : (m:ℝ)*(equalPairConstant*(∑ j, ‖ξ j‖))≤
      (m:ℝ)*(2*(weightedRootEnergy ξ (fun _ => 1)).toReal) := by nlinarith
  have hsmall := (mul_le_mul_iff_right₀ hmpos).mp hh
  exact (mul_le_mul_of_nonneg_right equalPairConstant_gt.le hsum).trans hsmall
theorem sampled_derivative_root_caps (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (hn : 256≤F.natDegree) (k : ℕ) (hk : 0<k)
    (hm : 223≤F.natDegree-k) (hksq : 4*F.natDegree≤k^2)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (w₀ u : ℂ) (hu : ‖u‖=1) (hD : affineLineDeficit F w₀ u≤(4/5:ℝ)) :
    (∀ j, ‖ξ j‖<(577/1000:ℝ)) ∧ (∑ j, ‖ξ j‖)<(229/100:ℝ) := by
  classical
  let G := monicIteratedDerivative F k
  have hkn : k+2≤F.natDegree := by omega
  have hG : G.Monic := monicIteratedDerivative_monic F hF k (by omega)
  have hdeg : G.natDegree=F.natDegree-k := monicIteratedDerivative_natDegree F hF k (by omega)
  have hGn : 223≤G.natDegree := by rw [hdeg]; exact hm
  have hGc : IsCentered G := monicIteratedDerivative_centered F hF hc k (by omega)
  have hcenter : ∑ j, ξ j=0 := by
    have hh := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
    rw [← hξ] at hh
    simpa only [Multiset.sum_coe,List.sum_ofFn] using hh
  have hnon : (Finset.univ : Finset (Fin G.natDegree)).Nonempty :=
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ξ j‖) hnon
  let R := ‖ξ i‖
  have hR : 0≤R := norm_nonneg _
  have hbound : ∀ j, ‖ξ j‖≤R := fun j => hmax j (Finset.mem_univ _)
  obtain ⟨hfinite,hupper⟩ := sampled_derivative_bound F hF hc k hk hkn ξ hξ R hR hbound w₀ u hu
  have hK := sampledErrorBound_large_degree F.natDegree k hn hk hkn hksq
  have hupper' : (weightedRootEnergy ξ (fun _ => 1)).toReal≤(4/5:ℝ)+(423/1000:ℝ)*R := by
    have he := mul_le_mul_of_nonneg_left hK.le hR
    nlinarith
  have hrad := centered_large_root_energy_radius hGn ξ hcenter hfinite i
  have hRcap : R<(577/1000:ℝ) := by change (181/100:ℝ)*R≤_ at hrad; nlinarith
  have hUcap : (weightedRootEnergy ξ (fun _ => 1)).toReal<(209/200:ℝ) := by nlinarith
  have hm2 : 2≤(monicIteratedDerivative F k).natDegree := by
    change 2≤G.natDegree
    omega
  have hsum := centered_root_energy_sum_bound hm2 ξ hcenter hfinite
  exact ⟨fun j => (hbound j).trans_lt hRcap,by nlinarith⟩
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Finset
open scoped Topology ENNReal
namespace EHP
theorem large_derivative_choice (n : ℕ) (hn : 256≤n) :
    let k := Nat.ceil (2*Real.sqrt (n:ℝ))
    0<k ∧ 256*k≤33*n ∧ 4*n≤k^2 ∧ 223≤n-k := by
  let k := Nat.ceil (2*Real.sqrt (n:ℝ))
  have hnR : (256:ℝ)≤n := by exact_mod_cast hn
  have hs := Real.sqrt_nonneg (n:ℝ)
  have hs2 := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
  have hs16 : (16:ℝ)≤Real.sqrt (n:ℝ) := by nlinarith
  have hlow : 2*Real.sqrt (n:ℝ)≤(k:ℝ) := Nat.le_ceil _
  have hupp : (k:ℝ)<2*Real.sqrt (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hkR : (0:ℝ)<k := by linarith
  have hk : 0<k := by exact_mod_cast hkR
  have hratioR : 256*(k:ℝ)≤33*(n:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs16)
      (show 0≤33*Real.sqrt (n:ℝ)+16 by positivity)]
  have hratio : 256*k≤33*n := by exact_mod_cast hratioR
  have hsquareR : 4*(n:ℝ)≤(k:ℝ)^2 := by nlinarith
  have hsquare : 4*n≤k^2 := by exact_mod_cast hsquareR
  have hdegree : 223≤n-k := by omega
  exact ⟨hk,hratio,hsquare,hdegree⟩
theorem large_degree_derivative_root_caps (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (hn : 256≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F
      (Nat.ceil (2*Real.sqrt (F.natDegree:ℝ)))).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F
      (Nat.ceil (2*Real.sqrt (F.natDegree:ℝ)))).roots)
    (w₀ u : ℂ) (hu : ‖u‖=1) (hD : affineLineDeficit F w₀ u≤(4/5:ℝ)) :
    (∀ j, ‖ξ j‖<(577/1000:ℝ)) ∧ (∑ j, ‖ξ j‖)<(229/100:ℝ) := by
  obtain ⟨hk,_,hsquare,hm⟩ := large_derivative_choice F.natDegree hn
  exact sampled_derivative_root_caps F hF hc hn _ hk hm hsquare ξ hξ w₀ u hu hD
end EHP
end
end
