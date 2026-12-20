import Conjectures.Erdos.P114.M0300
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open MeasureTheory Filter Metric Asymptotics Set
open scoped Topology
namespace EHP
theorem exterior_uniform_position_derivative (f : ℂ → ℂ)
    (hO : (fun w => f w-w) =O[Bornology.cobounded ℂ] (fun w : ℂ => w⁻¹))
    (hO' : (fun w => deriv f w-1) =O[Bornology.cobounded ℂ] (fun w : ℂ => (w⁻¹)^2)) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ →
      ‖f w-w‖ ≤ C/‖w‖ ∧ ‖deriv f w-1‖ ≤ C/‖w‖^2 := by
  obtain ⟨C₁,hC₁,hb₁⟩ := hO.exists_pos
  obtain ⟨C₂,hC₂,hb₂⟩ := hO'.exists_pos
  obtain ⟨R₁,_,hR₁⟩ := hasBasis_cobounded_norm.mem_iff.mp hb₁.bound
  obtain ⟨R₂,_,hR₂⟩ := hasBasis_cobounded_norm.mem_iff.mp hb₂.bound
  let C := max C₁ C₂
  let R := max 1 (max R₁ R₂)
  refine ⟨C,R,hC₁.trans_le (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hw₁ : R₁ ≤ ‖w‖ := (le_max_left R₁ R₂).trans ((le_max_right 1 _).trans hw)
  have hw₂ : R₂ ≤ ‖w‖ := (le_max_right R₁ R₂).trans ((le_max_right 1 _).trans hw)
  constructor
  · calc
      _ ≤ C₁*‖w⁻¹‖ := hR₁ hw₁
      _ ≤ C*‖w⁻¹‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = _ := by rw [norm_inv,div_eq_mul_inv]
  · calc
      _ ≤ C₂*‖(w⁻¹)^2‖ := hR₂ hw₂
      _ ≤ C*‖(w⁻¹)^2‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ = _ := by rw [norm_pow,norm_inv,inv_pow,div_eq_mul_inv]
theorem inverse_square_tail_integral (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun r : ℝ => (r⁻¹)^2) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, (r⁻¹)^2)=T⁻¹ := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hT
  have he := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hT
  refine ⟨?_,?_⟩
  · simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using hi
  · norm_num [Real.rpow_neg_one] at he
    simpa only [Real.rpow_neg_ofNat,zpow_neg,zpow_ofNat,inv_pow] using he
theorem uniform_ray_derivative_tail (f : ℂ → ℂ) (C R : ℝ) (_hC : 0 ≤ C)
    (hb : ∀ w : ℂ, R ≤ ‖w‖ → ‖deriv f w-1‖ ≤ C/‖w‖^2)
    (u : ℂ) (hu : ‖u‖=1) (T : ℝ) (hT : 0 < T) (hRT : R ≤ T) :
    IntegrableOn (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) (Ioi T) ∧
      (∫ r : ℝ in Ioi T, ‖deriv f (u*(r:ℂ))-1‖) ≤ C/T := by
  have hpow := inverse_square_tail_integral T hT
  have hm : Measurable (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) := by
    exact (((measurable_deriv f).comp (by fun_prop)).sub measurable_const).norm
  have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioi T),
      ‖deriv f (u*(r:ℂ))-1‖ ≤ C*(r⁻¹)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hT.trans hr
    have hn : ‖u*(r:ℂ)‖=r := by simp [hu,abs_of_pos hr0]
    have h := hb (u*(r:ℂ)) (by rw [hn]; exact hRT.trans hr.le)
    simpa only [hn,div_eq_mul_inv,inv_pow] using h
  have hi : IntegrableOn (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) (Ioi T) :=
    (hpow.1.const_mul C).mono' hm.aestronglyMeasurable (by simpa only [norm_norm] using hbound)
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi (hpow.1.const_mul C) hbound
  rw [integral_const_mul,hpow.2] at h
  exact h.trans_eq (div_eq_mul_inv C T).symm
end EHP
