import Conjectures.Erdos.P114.M0329
import Conjectures.Erdos.P114.M0231
noncomputable section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal NNReal
namespace EHP
section Flow
variable (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (hinj : ∀ β ∈ ball (0 : ℂ) R, InjOn (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
include hn hR hF hder hΦ0 hΦ hcomp hinj
theorem source_flow_target_image (K : Set ℂ) (hK : ∀ v ∈ K, R * ‖v‖ < 1)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    Φ β '' ((F 0).eval ⁻¹' K) = (F β).eval ⁻¹' (mobius β '' K) := by
  have hfib (v : ℂ) (hv : v ∈ K) :
      Φ β '' {z | (F 0).eval z = v} = {z | (F β).eval z = mobius β v} := by
    apply image_fiber_of_roots_map
    · rw [(hF 0 (mem_ball_self hR)).2]; omega
    · rw [(hF β hβ).2]; omega
    · exact mobius_source_fiber_roots n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj
        β hβ v (hK v hv)
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(F 0).eval z, hz, ?_⟩
    exact (hcomp z (hK _ hz) β hβ).symm
  · rintro ⟨v, hv, heq⟩
    have hw : w ∈ {z | (F β).eval z = mobius β v} := heq.symm
    rw [← hfib v hv] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    refine ⟨z, ?_, rfl⟩
    change (F 0).eval z ∈ K
    rwa [show (F 0).eval z = v from hz]
theorem source_flow_target_length
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (K : Set ℂ) (hK : ∀ v ∈ K, R * ‖v‖ < 1)
    (hcompact : IsCompact K) (hfinite : μH[1] ((F 0).eval ⁻¹' K) < ⊤)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' K)) =
      ∫⁻ z in (F 0).eval ⁻¹' K, (‖deriv (Φ β) z‖₊ : ℝ≥0∞) ∂(μH[1] : Measure ℂ) := by
  rw [← source_flow_target_image n hn F R hR Φ hF hder hΦ0 hΦ hcomp hinj K hK β hβ]
  have hn0 : 0 < (F 0).natDegree := by rw [(hF 0 (mem_ball_self hR)).2]; omega
  have hsource : IsCompact ((F 0).eval ⁻¹' K) :=
    ((F 0).isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn0)).isCompact_preimage hcompact
  apply hausdorffMeasure_image_eq_lintegral_deriv (Φ β) (deriv (Φ β))
    ((F 0).eval ⁻¹' K) hsource hfinite ((hinj β hβ).mono (fun z hz => hK _ hz))
  · intro z hz
    exact (han β hβ z (hK _ hz)).hasStrictDerivAt
  · intro z hz
    exact source_family_derivative_ne_zero n hn F R hR Φ hF hder hΦ0 hΦ hcomp
      han β z hβ (hK _ hz)
end Flow
end EHP
