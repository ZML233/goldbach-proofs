import Conjectures.Erdos.P114.M0664
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace EHP
def sampledEnergyFactor (k : ℕ) : ℝ :=
  Real.pi / (2*((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))
theorem sampledEnergyFactor_eq (k : ℕ) :
    sampledEnergyFactor k =
      1+Real.pi/2*(1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi) := by
  let s := (k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))
  change Real.pi/(2*s) = 1 + Real.pi/2*(1/s-2/Real.pi)
  rw [mul_sub,show Real.pi/2*(2/Real.pi)=1 by field_simp]
  ring
theorem sampledEnergyFactor_ge_one (k : ℕ) (hk : 0<k) : 1≤sampledEnergyFactor k := by
  rw [sampledEnergyFactor_eq]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sampledSine_upper_error_nonneg k hk))
def sampledUpperError (k : ℕ) : ℝ :=
  1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi
theorem sampled_inner_disk_energy (p : ℂ[X]) (hp : p.Monic) (hn : 0<p.natDegree)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (hunit : ∀ j, ‖ξ j‖≤1) (k : ℕ) (hk : 0<k) (ψ a₀ : ℝ) (ha₀ : 1≤a₀) :
    (1/2:ℝ)*(∫ z in closedBall (0:ℂ) a₀, ‖p.derivative.eval z/p.eval z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      Real.pi*(p.natDegree:ℝ)*a₀*sampledUpperError k -
        Real.pi/2*sampledUpperError k*(weightedRootEnergy ξ (fun _ => 1)).toReal := by
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let α := sampledUpperError k
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  have hα : 0≤α := sampledSine_upper_error_nonneg k hk
  have hi := sampled_interior_integrable p hp.ne_zero k hk ψ a₀ (by linarith)
  have hV := integrable_logDerivative_norm_disk p hp.ne_zero 0 a₀ (by linarith)
  have hm : (∫ z in closedBall (0:ℂ) a₀, ‖V z‖ *
      (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(V z).arg)-2/Real.pi)) ≤
      ∫ z in closedBall (0:ℂ) a₀, ‖V z‖*α := by
    apply integral_mono_ae hi (hV.mul_const α)
    exact Eventually.of_forall (fun z => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sampledSine_bounds k hk _).2 _) (norm_nonneg _))
  rw [integral_mul_const] at hm
  have hcorr := integral_logDerivative_norm_disk_with_root_energy p hp hn ξ hξ hunit a₀ ha₀
  change (∫ z in closedBall (0:ℂ) a₀, ‖V z‖) + Real.pi*U ≤ _ at hcorr
  change (1/2:ℝ)*_ ≤ Real.pi*(p.natDegree:ℝ)*a₀*α-Real.pi/2*α*U
  linarith only [hm,mul_le_mul_of_nonneg_right hcorr hα]
theorem root_energy_factor_le_sampled_unit {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal + sampledErrorBound m k := by
  subst m
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let α := 1/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ))))-2/Real.pi
  let Z := Real.pi/2*α*U
  let K := sampledErrorBound p.natDegree k
  let V (z : ℂ) := p.derivative.eval z/p.eval z
  have hα : 0≤α := sampledSine_upper_error_nonneg k hk
  have hinner :
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) 2, ‖V z‖ *
        (sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(V z).arg)-2/Real.pi)) ≤
        2*Real.pi*(p.natDegree:ℝ)*α-Z := by
    have h := sampled_inner_disk_energy p hp (by omega) ξ hξ hunit k hk ψ 2 (by norm_num)
    change (1/2:ℝ)*_ ≤ Real.pi*(p.natDegree:ℝ)*2*α-Z at h
    linarith only [h]
  obtain ⟨he,hnon⟩ := root_energy_le_of_sampled_disk_bounds p hp hn hc ξ hξ hunit k hk ψ
    (K-Z) (fun T hT => sampled_root_energy_disk_bound_of_error p hp ξ hξ k hk ψ T (K-Z)
      (by linarith) (sampled_disk_error_bound_of_interior p hp (by omega) ξ hξ hunit k hk ψ T Z hT hinner))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hnon] at hreal
  change U ≤ (sampledLineDeficit p k ψ).toReal+(K-Z) at hreal
  rw [sampledEnergyFactor_eq]
  change (1+Real.pi/2*α)*U ≤ (sampledLineDeficit p k ψ).toReal+K
  dsimp only [Z] at hreal
  linarith only [hreal]
theorem root_energy_factor_le_sampled_radius_of_unit (p : ℂ[X]) (hp : p.Monic)
    (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (R : ℝ) (hR : 0≤R)
    (hbound : ∀ j, ‖ξ j‖≤R) (k : ℕ) (ψ K : ℝ)
    (hunitEst : ∀ (g : ℂ[X]), g.Monic → g.natDegree=p.natDegree → IsCentered g →
      ∀ η : Fin p.natDegree → ℂ, (List.ofFn η : Multiset ℂ)=g.roots → (∀ j, ‖η j‖≤1) →
      sampledEnergyFactor k*(weightedRootEnergy η (fun _ => 1)).toReal ≤
        (sampledLineDeficit g k ψ).toReal+K) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal + R*K := by
  rcases hR.eq_or_lt with hR | hR
  · have hzero : ξ=fun _ => 0 := by
      funext j
      exact norm_eq_zero.mp (le_antisymm (by simpa only [←hR] using hbound j) (norm_nonneg _))
    simp only [hzero,weightedRootEnergy_constant,ENNReal.toReal_zero,mul_zero,←hR,zero_mul,add_zero]
    exact ENNReal.toReal_nonneg
  · let q := p.scaleRoots ((R⁻¹:ℝ):ℂ)
    let η := fun j : Fin p.natDegree => ((R⁻¹:ℝ):ℂ)*ξ j
    have hq : q.Monic := (monic_scaleRoots_iff _).mpr hp
    have hd : q.natDegree=p.natDegree := natDegree_scaleRoots _ _
    have hη : (List.ofFn η : Multiset ℂ)=q.roots :=
      root_enumeration_scaleRoots p ξ hξ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hR.ne'))
    have hunit : ∀ j, ‖η j‖≤1 := by
      intro j
      dsimp only [η]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hR).le]
      exact (mul_le_mul_of_nonneg_left (hbound j) (inv_pos.mpr hR).le).trans_eq (inv_mul_cancel₀ hR.ne')
    have hh := hunitEst q hq hd
      (centered_scaleRoots p hc _) η hη hunit
    dsimp only [q,η] at hh
    rw [weightedRootEnergy_positive_scale ξ (fun _ => 1) R⁻¹ (inv_pos.mpr hR),
      sampledLineDeficit_scaleRoots_positive p R⁻¹ (inv_pos.mpr hR),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr hR).le] at hh
    have hmul := mul_le_mul_of_nonneg_left hh hR.le
    simpa only [mul_add,mul_left_comm (sampledEnergyFactor k) R⁻¹,←mul_assoc,
      mul_inv_cancel₀ hR.ne',one_mul] using hmul
theorem root_energy_factor_le_sampled_radius (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (R : ℝ) (hR : 0≤R)
    (hbound : ∀ j, ‖ξ j‖≤R) (k : ℕ) (hk : 0<k) (ψ : ℝ) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal + R*sampledErrorBound p.natDegree k := by
  apply root_energy_factor_le_sampled_radius_of_unit p hp hc ξ hξ R hR hbound k ψ
  intro g hg hd hgc η hη hunit
  exact root_energy_factor_le_sampled_unit g hg hn hd hgc η hη hunit k hk ψ
theorem sampled_derivative_energy_gain_of_unit (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hbound : ∀ j, ‖ξ j‖≤R)
    (w₀ u : ℂ) (hu : ‖u‖=1) (K : ℝ)
    (hunitEst : ∀ (g : ℂ[X]), g.Monic → g.natDegree=F.natDegree-k → IsCentered g →
      ∀ η : Fin (F.natDegree-k) → ℂ, (List.ofFn η : Multiset ℂ)=g.roots → (∀ j, ‖η j‖≤1) →
      sampledEnergyFactor k*(weightedRootEnergy η (fun _ => 1)).toReal ≤
        (sampledLineDeficit g k u.arg).toReal+K) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      affineLineDeficit F w₀ u + R*K := by
  let G := monicIteratedDerivative F k
  have hG : G.Monic := monicIteratedDerivative_monic F hF k (by omega)
  have hd : G.natDegree=F.natDegree-k := monicIteratedDerivative_natDegree F hF k (by omega)
  have hGc : IsCentered G := monicIteratedDerivative_centered F hF hc k (by omega)
  have hunitG : ∀ (g : ℂ[X]), g.Monic → g.natDegree=G.natDegree → IsCentered g →
      ∀ η : Fin G.natDegree → ℂ, (List.ofFn η : Multiset ℂ)=g.roots → (∀ j, ‖η j‖≤1) →
      sampledEnergyFactor k*(weightedRootEnergy η (fun _ => 1)).toReal ≤
        (sampledLineDeficit g k u.arg).toReal+K := by rw [hd]; exact hunitEst
  have hh := root_energy_factor_le_sampled_radius_of_unit G hG hGc ξ hξ R hR hbound k u.arg K hunitG
  have hrolle := monicIteratedDerivative_sampled_bound F hF k hk (by omega) w₀ u.arg
  have hphase : Complex.exp ((u.arg:ℂ)*Complex.I)=u := by
    simpa only [hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u
  rw [hphase] at hrolle
  have hD := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrolle
  rw [ENNReal.toReal_ofReal (affineLineDeficit_nonneg F hF (by omega) w₀ u hu)] at hD
  exact hh.trans (add_le_add hD (le_refl _))
theorem sampled_derivative_energy_gain (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hbound : ∀ j, ‖ξ j‖≤R)
    (w₀ u : ℂ) (hu : ‖u‖=1) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      affineLineDeficit F w₀ u + R*sampledErrorBound (F.natDegree-k) k := by
  apply sampled_derivative_energy_gain_of_unit F hF hc k hk hkn ξ hξ R hR hbound w₀ u hu
  intro g hg hd hgc η hη hunit
  exact root_energy_factor_le_sampled_unit g hg (by omega) hd hgc η hη hunit k hk u.arg
end EHP
