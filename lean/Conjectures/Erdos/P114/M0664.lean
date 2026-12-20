import Conjectures.Erdos.P114.M0474
import Conjectures.Erdos.P114.M0427
import Conjectures.Erdos.P114.M0541
import Conjectures.Erdos.P114.M0454
import Conjectures.Erdos.P114.M0656
section
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem monicIteratedDerivative_sampled_bound (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ F.natDegree) (w₀ : ℂ) (ψ : ℝ) :
    sampledLineDeficit (monicIteratedDerivative F k) k ψ ≤
      ENNReal.ofReal (affineLineDeficit F w₀ (Complex.exp ((ψ : ℂ)*Complex.I))) := by
  apply sampledLineDeficit_le_affineLineDeficit F _ hF (by omega) k hk
    (F.natDegree.descFactorial k : ℝ)
  · exact_mod_cast (Nat.descFactorial_pos.mpr hkn).ne'
  · simpa only [Complex.ofReal_natCast] using monicIteratedDerivative_identity F k hkn
  · rw [monicIteratedDerivative_natDegree F hF k hkn, Nat.sub_add_cancel hkn]
theorem affineLineDeficit_target_angle_periodic (G : ℂ[X]) (hG : G.Monic)
    (hn : 0 < G.natDegree) :
    Function.Periodic (fun φ : ℝ => affineLineDeficit G 0
      (Complex.exp ((φ : ℂ)*Complex.I))) Real.pi := by
  intro φ
  dsimp only
  rw [show (((φ+Real.pi : ℝ) : ℂ)*Complex.I) =
      (φ : ℂ)*Complex.I+(Real.pi : ℂ)*Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  exact affineLineDeficit_neg_direction G hG hn 0 _ (Complex.norm_exp_ofReal_mul_I φ)
theorem angular_deficit_chart_change (G : ℂ[X]) (hG : G.Monic) (hn : 0 < G.natDegree) :
    (∫⁻ φ in Icc (0 : ℝ) Real.pi, ENNReal.ofReal
      (affineLineDeficit G 0 (Complex.exp ((φ : ℂ)*Complex.I)))) =
    ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2), ENNReal.ofReal
      (affineLineDeficit G 0 (Complex.exp ((φ : ℂ)*Complex.I))) := by
  have hp : Function.Periodic (fun φ : ℝ => ENNReal.ofReal
      (affineLineDeficit G 0 (Complex.exp ((φ : ℂ)*Complex.I)))) Real.pi :=
    (affineLineDeficit_target_angle_periodic G hG hn).comp ENNReal.ofReal
  have h := periodic_setLIntegral _ Real.pi Real.pi_pos hp 0 (-(Real.pi/2))
  rw [zero_add, show -(Real.pi/2)+Real.pi=Real.pi/2 by ring] at h
  simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc] using h
set_option maxHeartbeats 900000 in
theorem integral_sampledLineDeficit (G : ℂ[X]) (hG : G.Monic)
    (hn : 0 < G.natDegree) (k : ℕ) :
    (∫⁻ ψ in Icc (0 : ℝ) Real.pi, sampledLineDeficit G k ψ) =
      ∫⁻ φ in Icc (0 : ℝ) Real.pi, ENNReal.ofReal
        (affineLineDeficit G 0 (Complex.exp ((φ : ℂ)*Complex.I))) := by
  let I := Icc (0 : ℝ) Real.pi
  let M (φ θ h : ℝ) := (G.natDegree : ℝ≥0∞)-polynomialAngularCount G φ θ h
  have hM : Measurable (fun v : ℝ × (ℝ × ℝ) => M v.1 v.2.1 v.2.2) :=
    measurable_const.sub (measurable_polynomialAngularCount G)
  have hS : Measurable (fun v : ℝ × (ℝ × ℝ) => M (v.1-(k : ℝ)*v.2.1) v.2.1 v.2.2) :=
    measurable_const.sub (measurable_sampled_intersection_count G k)
  have hM' : Measurable (fun v : (ℝ × ℝ) × ℝ => M v.1.1 v.1.2 v.2) := by
    simpa only [Function.comp_def] using! hM.comp (show Measurable
      (fun v : (ℝ × ℝ) × ℝ => (v.1.1,(v.1.2,v.2))) by fun_prop)
  have hS' : Measurable (fun v : (ℝ × ℝ) × ℝ => M (v.1.1-(k : ℝ)*v.1.2) v.1.2 v.2) := by
    simpa only [Function.comp_def] using! hS.comp (show Measurable
      (fun v : (ℝ × ℝ) × ℝ => (v.1.1,(v.1.2,v.2))) by fun_prop)
  have hMi : Measurable (fun v : ℝ × ℝ => ∫⁻ h : ℝ, M v.1 v.2 h) := hM'.lintegral_prod_right
  have hSi : Measurable (fun v : ℝ × ℝ => ∫⁻ h : ℝ, M (v.1-(k : ℝ)*v.2) v.2 h) :=
    hS'.lintegral_prod_right
  have hshift (θ : ℝ) :
      (∫⁻ ψ in I, ∫⁻ h : ℝ, M (ψ-(k : ℝ)*θ) θ h) =
        ∫⁻ ψ in I, ∫⁻ h : ℝ, M ψ θ h := by
    have hp : Function.Periodic (fun ψ => ∫⁻ h : ℝ, M ψ θ h) Real.pi := by
      intro ψ
      apply lintegral_congr
      intro h
      simp only [M, polynomialAngularCount_periodic G θ h ψ]
    simpa only [sub_eq_add_neg] using
      periodic_lintegral_comp_add _ Real.pi Real.pi_pos hp (-((k : ℝ)*θ))
  have hrepr (φ : ℝ) : (2 : ℝ≥0∞)⁻¹*(∫⁻ θ in I, ∫⁻ h : ℝ, M φ θ h) =
      ENNReal.ofReal (affineLineDeficit G 0 (Complex.exp ((φ : ℂ)*Complex.I))) := by
    simp_rw [M, polynomialAngularCount_eq_intersections]
    rw [← affineLineDeficit_crofton G hG hn _ _ (Complex.norm_exp_ofReal_mul_I φ),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num), one_mul]
  calc
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ ψ in I, ∫⁻ θ in I, ∫⁻ h : ℝ, M (ψ-(k : ℝ)*θ) θ h := by
      exact lintegral_const_mul' _ _ (by norm_num)
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in I, ∫⁻ ψ in I, ∫⁻ h : ℝ, M (ψ-(k : ℝ)*θ) θ h := by
      apply congrArg (fun x : ℝ≥0∞ => (2 : ℝ≥0∞)⁻¹ * x)
      exact lintegral_lintegral_swap hSi.aemeasurable
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ θ in I, ∫⁻ ψ in I, ∫⁻ h : ℝ, M ψ θ h := by simp_rw [hshift]
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ ψ in I, ∫⁻ θ in I, ∫⁻ h : ℝ, M ψ θ h := by
      apply congrArg (fun x : ℝ≥0∞ => (2 : ℝ≥0∞)⁻¹ * x)
      exact (lintegral_lintegral_swap hMi.aemeasurable).symm
    _ = _ := by
      rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)]
      exact lintegral_congr hrepr
theorem sampledLineDeficit_mean_eq_root_energy (G : ℂ[X]) (hG : G.Monic)
    (hn : 0 < G.natDegree) (k : ℕ) (ξ : Fin G.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = G.roots) :
    (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ ψ in Icc (0 : ℝ) Real.pi,
      sampledLineDeficit G k ψ) = weightedRootEnergy ξ (fun _ => 1) := by
  rw [integral_sampledLineDeficit G hG hn, angular_deficit_chart_change G hG hn,
    angular_mean_eq_weightedRootEnergy G hG hn ξ hξ]
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem sampled_derivative_root_energy_bound (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hbound : ∀ j, ‖ξ j‖≤R)
    (w₀ u : ℂ) (hu : ‖u‖=1) :
    weightedRootEnergy ξ (fun _ => 1)≤
      ENNReal.ofReal (affineLineDeficit F w₀ u+R*sampledErrorBound (F.natDegree-k) k) := by
  let G := monicIteratedDerivative F k
  have hG : G.Monic := monicIteratedDerivative_monic F hF k (by omega)
  have hdeg : G.natDegree=F.natDegree-k := monicIteratedDerivative_natDegree F hF k (by omega)
  have hGn : 2≤G.natDegree := by rw [hdeg]; omega
  have hGc : IsCentered G := monicIteratedDerivative_centered F hF hc k (by omega)
  have hphase : Complex.exp ((u.arg:ℂ)*Complex.I)=u := by
    simpa only [hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u
  have hrolle := monicIteratedDerivative_sampled_bound F hF k hk (by omega) w₀ u.arg
  rw [hphase] at hrolle
  have hroot := root_energy_le_sampled_radius G hG hGn hGc ξ hξ R hR hbound k hk u.arg
  have h := hroot.trans (add_le_add hrolle
    (le_rfl : ENNReal.ofReal (R*sampledErrorBound G.natDegree k)≤_))
  have hD := affineLineDeficit_nonneg F hF (by omega) w₀ u hu
  have hK := sampledErrorBound_nonneg G.natDegree k (by omega) hk
  rw [← ENNReal.ofReal_add hD (mul_nonneg hR hK),
    show sampledErrorBound G.natDegree k=sampledErrorBound (F.natDegree-k) k by rw [hdeg]] at h
  exact h
theorem sampled_derivative_bound (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hbound : ∀ j, ‖ξ j‖≤R)
    (w₀ u : ℂ) (hu : ‖u‖=1) :
    weightedRootEnergy ξ (fun _ => 1)<⊤ ∧
      (weightedRootEnergy ξ (fun _ => 1)).toReal-
        R*sampledErrorBound (F.natDegree-k) k≤affineLineDeficit F w₀ u := by
  have h := sampled_derivative_root_energy_bound F hF hc k hk hkn ξ hξ R hR hbound w₀ u hu
  have hD := affineLineDeficit_nonneg F hF (by omega) w₀ u hu
  have hK := sampledErrorBound_nonneg (F.natDegree-k) k (by omega) hk
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (add_nonneg hD (mul_nonneg hR hK))] at ht
  linarith
end EHP
end
end
