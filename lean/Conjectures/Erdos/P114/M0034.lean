import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Liouville
noncomputable section
open Metric Set
namespace EHP
theorem exists_buffered_neighborhood (K U : Set ℂ) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V L : Set ℂ, ∃ ρ > (0 : ℝ), IsOpen V ∧ K ⊆ V ∧
      IsCompact L ∧ L ⊆ U ∧ ∀ z ∈ V, closedBall z (2 * ρ) ⊆ L := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨thickening (δ / 4) K, cthickening δ K, δ / 4, by positivity,
    isOpen_thickening, self_subset_thickening (by positivity) K, hK.cthickening,
    hsub, ?_⟩
  intro z hz w hw
  obtain ⟨a, ha, hza⟩ := mem_thickening_iff.mp hz
  apply thickening_subset_cthickening δ K
  apply mem_thickening_iff.mpr
  refine ⟨a, ha, ?_⟩
  have hwz : dist w z ≤ 2 * (δ / 4) := mem_closedBall.mp hw
  exact (dist_triangle w z a).trans_lt (by linarith)
theorem buffered_ball_subset (U V L : Set ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hLU : L ⊆ U) (hbuffer : ∀ z ∈ V, closedBall z (2 * ρ) ⊆ L)
    (z x : ℂ) (hz : z ∈ V) (hx : dist x z ≤ ρ) :
    x ∈ L ∧ closedBall x ρ ⊆ U := by
  refine ⟨hbuffer z hz (mem_closedBall.mpr (by linarith)), ?_⟩
  intro w hw
  apply hLU
  apply hbuffer z hz
  apply mem_closedBall.mpr
  exact (dist_triangle w x z).trans (by have H := mem_closedBall.mp hw; linarith)
theorem analytic_derivative_bound_on_buffer (f : ℂ → ℂ) (U : Set ℂ)
    (hf : AnalyticOnNhd ℂ f U) (B ρ : ℝ) (hρ : 0 < ρ)
    (hb : ∀ z ∈ U, ‖f z‖ ≤ B) (x : ℂ) (hball : closedBall x ρ ⊆ U) :
    ‖deriv f x‖ ≤ B / ρ := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
  · refine ⟨(hf.differentiableOn.mono (ball_subset_closedBall.trans hball)), ?_⟩
    exact hf.continuousOn.mono (by simpa only [closure_ball x hρ.ne'] using hball)
  · exact fun z hz => hb z (hball (sphere_subset_closedBall hz))
end EHP
