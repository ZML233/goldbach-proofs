import Conjectures.Erdos.P114.M0282
import Conjectures.Erdos.P114.M0126
noncomputable section
open Metric Set Filter
open scoped Topology
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [ProperSpace E]
omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem exists_uniform_holomorphic_ode_family (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hα : ∀ z ∈ U, ‖α z‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ γ : ℂ → ℂ → E,
      ∀ z ∈ U, γ z 0 = α z ∧
        (∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t) ∧
        (∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B + 1) ∧
        (∀ t ∈ ball (0 : ℂ) R, ‖γ z t - α z‖ ≤ M * ‖t‖) := by
  classical
  obtain ⟨R, hR, M, hM, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  choose f hf0 hfd hfB hfdiff using (fun z : U => H (α z) (hα z z.property))
  let γ : ℂ → ℂ → E := fun z t => if hz : z ∈ U then f ⟨z, hz⟩ t else α z
  refine ⟨R, hR, M, hM, γ, fun z hz => ?_⟩
  simp only [γ, dite_eq_left hz]
  refine ⟨hf0 ⟨z, hz⟩, hfd ⟨z, hz⟩, ?_, hfdiff ⟨z, hz⟩⟩
  intro t ht
  calc
    ‖f ⟨z, hz⟩ t‖ ≤ ‖f ⟨z, hz⟩ t - α z‖ + ‖α z‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + B := add_le_add (hfB ⟨z, hz⟩ t (ball_subset_closedBall ht)) (hα z hz)
    _ = B + 1 := by ring
theorem bounded_ode_family_continuousOn (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (hα : ContinuousOn α U) (γ : ℂ → ℂ → E) (R B : ℝ)
    (h0 : ∀ z ∈ U, γ z 0 = α z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t)
    (hbound : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : ContinuousOn (fun z => γ z β) U := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV B
  intro z hz
  have H (w : ℂ) (hw : w ∈ U) :
      ‖γ w β - γ z β‖ ≤ ‖α w - α z‖ * Real.exp (‖β‖ * L) := by
    simpa only [h0 w hw, h0 z hz] using
      holomorphic_ode_stability V (γ w) (γ z) R L (hflow w hw) (hflow z hz)
        (fun t ht => hLip _ _ (hbound w hw t ht) (hbound z hz t ht)) β hβ
  have hlim : Tendsto (fun w => ‖α w - α z‖ * Real.exp (‖β‖ * L))
      (𝓝[U] z) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      ((hα z hz).tendsto.sub_const (α z)).norm.mul_const (Real.exp (‖β‖ * L))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact H w hw
theorem bounded_ode_family_injOn (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (α : ℂ → E) (U : Set ℂ)
    (hα : InjOn α U) (γ : ℂ → ℂ → E) (R B : ℝ)
    (h0 : ∀ z ∈ U, γ z 0 = α z)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, HasDerivAt (γ z) (V (γ z t)) t)
    (hbound : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B)
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : InjOn (fun z => γ z β) U := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV B
  intro z hz w hw heq
  change γ z β = γ w β at heq
  apply hα hz hw
  have H := holomorphic_ode_reverse_stability V (γ z) (γ w) R L (hflow z hz) (hflow w hw)
    (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β hβ
  rw [h0 z hz, h0 w hw, heq, sub_self, norm_zero, zero_mul] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
end EHP
