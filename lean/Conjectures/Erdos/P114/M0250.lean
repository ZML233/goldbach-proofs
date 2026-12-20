import Conjectures.Erdos.P114.M0239
import Conjectures.Erdos.P114.M0186
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology
namespace EHP
theorem mobius_flow_critical_values_image (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hcenter : IsCentered (F 0))
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hpole : ∀ β ∈ U, ∀ ζ ∈ (F 0).derivative.roots, 1-β*(F 0).eval ζ ≠ 0)
    (β : ℂ) (hβ : β ∈ U) :
    criticalValues (F β) = mobius β '' criticalValues (F 0) := by
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2]; omega)
  ext w
  rw [← criticalResultant_eq_zero_iff n hn (F β) (hF β hβ).1 (hF β hβ).2 w,
    mobius_flow_critical_resultant n hn F U hU hUc h0 hF hcenter hder hpole w β hβ,
    Multiset.prod_eq_zero_iff]
  constructor
  · intro hw
    obtain ⟨ζ, hζ, he⟩ := Multiset.mem_map.mp hw
    exact ⟨(F 0).eval ζ, ⟨ζ, (mem_roots hne).mp hζ, rfl⟩, sub_eq_zero.mp he⟩
  · rintro ⟨v, ⟨ζ, hζ, rfl⟩, rfl⟩
    exact Multiset.mem_map.mpr ⟨ζ, (mem_roots hne).mpr hζ, sub_self _⟩
theorem unit_disk_mobius_critical_values_image (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (β : ℂ) (hβ : ‖β‖ < 1) :
    criticalValues (F β) = mobius β '' criticalValues (F 0) := by
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  exact mobius_flow_critical_values_image n hn F (ball 0 1) isOpen_ball
    (convex_ball (0:ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht ζ hζ => mobius_denominator_ne_zero
      (by simpa only [mem_ball, dist_zero_right] using ht)
      (hcv ζ ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega))).mp hζ)))
    β (by simpa only [mem_ball, dist_zero_right] using hβ)
end EHP
