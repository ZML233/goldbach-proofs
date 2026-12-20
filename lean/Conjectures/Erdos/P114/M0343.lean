import Conjectures.Erdos.P114.M0332
import Conjectures.Erdos.P114.M0188
import Conjectures.Erdos.P114.M0103
import Mathlib.Analysis.Normed.Group.Bounded
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_bounded_rational_neighborhood (D : ℂ[X]) (K : Set ℂ)
    (hK : IsCompact K) (hD : ∀ z ∈ K, D.eval z ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧
      (∀ z ∈ U, D.eval z ≠ 0) ∧
      ∃ B > (0 : ℝ), ∀ z ∈ U, ‖(z, (D.eval z)⁻¹)‖ ≤ B := by
  let α : ℂ → ℂ × ℂ := fun z => (z, (D.eval z)⁻¹)
  obtain ⟨T, hKT, hT, hbounded⟩ :=
    exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hK
      (fun z hz => continuousAt_id.prodMk (D.continuous.continuousAt.inv₀ (hD z hz)))
  obtain ⟨B, hB, hBbound⟩ := hbounded.exists_pos_norm_le
  let U := T ∩ {z | D.eval z ≠ 0}
  have hopen : IsOpen {z : ℂ | D.eval z ≠ 0} :=
    (isClosed_singleton.preimage D.continuous).isOpen_compl
  refine ⟨U, hT.inter hopen, (fun z hz => ⟨hKT hz, hD z hz⟩),
    (fun z hz => hz.2), B, hB, ?_⟩
  intro z hz
  exact hBbound _ (mem_image_of_mem _ hz.1)
theorem rational_flow_polynomial_projection (p G N D : ℂ[X]) (χ g : ℂ → ℂ)
    (R : ℝ) (hR : 0 < R)
    (hidentity : ∀ z, D.eval z ≠ 0 →
      p.derivative.eval z * (N.eval z / D.eval z) = G.eval (p.eval z))
    (hD : ∀ t ∈ ball (0 : ℂ) R, D.eval (χ t) ≠ 0)
    (hχ : ∀ t ∈ ball (0 : ℂ) R, HasDerivAt χ (N.eval (χ t) / D.eval (χ t)) t)
    (hg : ∀ t ∈ ball (0 : ℂ) R, HasDerivAt g (G.eval (g t)) t)
    (h0 : p.eval (χ 0) = g 0) :
    ∀ t ∈ ball (0 : ℂ) R, p.eval (χ t) = g t := by
  have heq := holomorphic_ode_unique G.eval (g 0)
    ((AnalyticOnNhd.eval_polynomial G) _ (mem_univ _))
    (fun t => p.eval (χ t)) g (ball (0 : ℂ) R) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) (fun t ht => by
      simpa only [hidentity (χ t) (hD t ht)] using! (p.hasDerivAt (χ t)).comp t (hχ t ht))
    hg h0 rfl
  exact fun t ht => heq ht
end EHP
