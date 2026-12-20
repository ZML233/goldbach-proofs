import Conjectures.Erdos.P114.M0592
import Conjectures.Erdos.P114.M0664
import Conjectures.Erdos.P114.M0587
noncomputable section
open Complex Polynomial Set
open scoped ENNReal
namespace EHP
theorem finite_derivative_root_radius (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (w₀ u : ℂ) (hu : ‖u‖=1) :
    ∃ i, (∀ j, ‖ξ j‖≤‖ξ i‖) ∧ weightedRootEnergy ξ (fun _ => 1)<⊤ ∧
      2*equalPairConstant*‖ξ i‖≤(weightedRootEnergy ξ (fun _ => 1)).toReal ∧
      (weightedRootEnergy ξ (fun _ => 1)).toReal≤
        affineLineDeficit F w₀ u+sampledErrorBound (F.natDegree-k) k*‖ξ i‖ := by
  classical
  let G := monicIteratedDerivative F k
  have hm := monicIteratedDerivative_natDegree F hF k (by omega)
  have hm₂ : 2≤G.natDegree := by dsimp only [G]; omega
  have hG := monicIteratedDerivative_monic F hF k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc k (by omega)
  have hcenter : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hn : (Finset.univ : Finset (Fin G.natDegree)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖ξ j‖) hn
  have hbound (j) := hi j (Finset.mem_univ _)
  obtain ⟨hf,he⟩ := sampled_derivative_bound F hF hc k hk hkn ξ hξ ‖ξ i‖ (norm_nonneg _) hbound w₀ u hu
  have hrad := ENNReal.toReal_mono hf.ne (centered_root_sharp_radius hm₂ ξ hcenter i)
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg)
    (norm_nonneg _))] at hrad
  exact ⟨i,hbound,hf,hrad,by linarith only [he]⟩
theorem finite_derivative_root_energy_cap (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (w₀ u : ℂ) (hu : ‖u‖=1) (L : ℝ) (hL : affineLineDeficit F w₀ u≤L)
    (hK : sampledErrorBound (F.natDegree-k) k<2*(913/1000:ℝ)) :
    let A := L/(2*(913/1000:ℝ)-sampledErrorBound (F.natDegree-k) k)
    (∀ j, ‖ξ j‖≤A) ∧ weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal (2*equalPairConstant*A) := by
  dsimp only
  let K := sampledErrorBound (F.natDegree-k) k
  let A := L/(2*(913/1000:ℝ)-K)
  have hK₀ : 0≤K := sampledErrorBound_nonneg _ _ (by omega) hk
  have hd : 0<2*(913/1000:ℝ)-K := sub_pos.mpr hK
  obtain ⟨i,hmax,hf,hl,hr⟩ := finite_derivative_root_radius F hF hc k hk hkn ξ hξ w₀ u hu
  have hR : ‖ξ i‖≤A := by
    apply (le_div_iff₀ hd).mpr
    have hc₀ := mul_le_mul_of_nonneg_right equalPairConstant_gt.le (norm_nonneg (ξ i))
    change (weightedRootEnergy ξ (fun _ => 1)).toReal≤affineLineDeficit F w₀ u+K*‖ξ i‖ at hr
    linarith only [hc₀,hr,hl,hL]
  have hA : 0≤A := (norm_nonneg _).trans hR
  have hid : A*(2*(913/1000:ℝ)-K)=L := div_mul_cancel₀ _ hd.ne'
  have hE : (weightedRootEnergy ξ (fun _ => 1)).toReal≤2*equalPairConstant*A := by
    change (weightedRootEnergy ξ (fun _ => 1)).toReal≤affineLineDeficit F w₀ u+K*‖ξ i‖ at hr
    linarith only [hr,hL,mul_le_mul_of_nonneg_left hR hK₀,hid,
      mul_le_mul_of_nonneg_right equalPairConstant_gt.le hA]
  refine ⟨fun j => (hmax j).trans hR,?_⟩
  simpa only [ENNReal.ofReal_toReal hf.ne] using ENNReal.ofReal_le_ofReal hE
end EHP
