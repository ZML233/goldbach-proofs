import Conjectures.Erdos.P114.M0590
import Conjectures.Erdos.P114.M0186
noncomputable section
open Polynomial Complex Metric Set Filter
open scoped Topology ENNReal ComplexConjugate
namespace EHP
theorem boundary_critical_values_image (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hlim : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (Polynomial.toFn n p))) :
    criticalValues p = mobius ξ '' criticalValues (F 0) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
  ext w
  rw [← criticalResultant_eq_zero_iff n hn p hp hd w,
    boundary_critical_resultant n hn F hF hder hcv ξ hξ hpole p hp hd hlim w,
    Multiset.prod_eq_zero_iff]
  constructor
  · intro hw
    obtain ⟨ζ, hζ, he⟩ := Multiset.mem_map.mp hw
    exact ⟨(F 0).eval ζ, ⟨ζ, (mem_roots hne).mp hζ, rfl⟩, sub_eq_zero.mp he⟩
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    exact Multiset.mem_map.mpr ⟨ζ, (mem_roots hne).mpr hζ, sub_self _⟩
theorem boundary_deficit_with_critical_image (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      criticalValues p = mobius ξ '' criticalValues (F 0) ∧
      (criticalValues p ⊆ range (fun t : ℝ => -conj ξ / 2 + conj (I * ξ) * (t : ℂ))) ∧
      boundaryLineDeficit n F ξ = ENNReal.ofReal
        (affineLineDeficit p (-conj ξ / 2) (conj (I * ξ))) := by
  obtain ⟨p, hp, hd, hc, hcoeff, hline, hlim⟩ :=
    exists_mobius_boundary_length_limit n hn F hF hder hcv ξ hξ hpole
  refine ⟨p, hp, hd, hc,
    boundary_critical_values_image n hn F hF hder (fun ζ hζ => (hcv ζ hζ).le)
      ξ hξ hpole p hp hd hcoeff, ?_, ?_⟩
  · rw [limiting_line_parametrization ξ hξ]
    rintro v ⟨ζ, hζ, rfl⟩
    exact hline ζ hζ
  · have H := (radial_normalized_mobius_length_limit n F ξ hξ _ hlim).comp tendsto_boundaryRadius
    have H' : Tendsto (fun k => ENNReal.ofReal (normalizedLengthDeficit n F (boundaryRadius k) ξ))
        atTop (𝓝 (ENNReal.ofReal (affineLineDeficit p (-conj ξ / 2) (conj (I * ξ))))) := by
      simpa only [normalizedLengthDeficit, Function.comp_apply] using!
        (ENNReal.continuous_ofReal.tendsto _).comp H
    exact H'.liminf_eq
theorem mobius_sub_eq (ξ v₁ v₂ : ℂ)
    (h₁ : 1 - ξ * v₁ ≠ 0) (h₂ : 1 - ξ * v₂ ≠ 0) :
    mobius ξ v₁ - mobius ξ v₂ = (v₁ - v₂) / ((1 - ξ * v₁) * (1 - ξ * v₂)) := by
  unfold mobius
  field_simp [h₁, h₂, show 1 - v₁ * ξ ≠ 0 by simpa only [mul_comm] using h₁,
    show 1 - v₂ * ξ ≠ 0 by simpa only [mul_comm] using h₂]
  ring
theorem norm_mobius_sub (ξ v₁ v₂ : ℂ)
    (h₁ : 1 - ξ * v₁ ≠ 0) (h₂ : 1 - ξ * v₂ ≠ 0) :
    ‖mobius ξ v₁ - mobius ξ v₂‖ =
      ‖v₁ - v₂‖ / (‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖) := by
  rw [mobius_sub_eq ξ v₁ v₂ h₁ h₂, norm_div, norm_mul]
end EHP
