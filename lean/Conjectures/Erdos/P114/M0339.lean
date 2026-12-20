import Conjectures.Erdos.P114.M0330
import Conjectures.Erdos.P114.M0106
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem general_source_velocity_bound (n : ℕ) (hn : 0 < n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (Φ : ℂ → ℂ → ℂ) (U : Set ℂ) (R D : ℝ)
    (hF : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n)
    (hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R))
    (hbound : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ‖Φ t z‖ ≤ D) :
    ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧
        ‖(G.comp (F t) / (F t).derivative).eval (Φ t z)‖ ≤ Bg := by
  intro β hβ
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa only [mem_ball, dist_zero_right] using hβ)
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn (hcoeff.mono hsub)
  have ha := analytic_targetQuotient_eval n hn G
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × ℂ) (max B D)).exists_bound_of_continuousOn
    (ha.continuousOn.mono (subset_univ _))
  refine ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_zero_right] using hβr),
    D, C, ?_⟩
  intro t ht z hz
  have htR := hsub (ball_subset_closedBall ht)
  refine ⟨hbound t htR z hz, ?_⟩
  have hstate : ‖(Polynomial.toFn n (F t), Φ t z)‖ ≤ max B D :=
    norm_prod_le_iff.mpr ⟨(hB t (ball_subset_closedBall ht)).trans (le_max_left _ _),
      (hbound t htR z hz).trans (le_max_right _ _)⟩
  have H := hC (Polynomial.toFn n (F t), Φ t z) (by simpa only [mem_closedBall, dist_zero_right] using hstate)
  simpa only [monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2] using H
theorem general_source_parameter_chain_rule (n : ℕ) (hn : 0 < n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (Φ : ℂ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (R D : ℝ)
    (hF : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n)
    (hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R))
    (hbound : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ‖Φ t z‖ ≤ D)
    (han : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U)
    (hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t)
    (y : ℂ → ℂ) (hy : AnalyticOnNhd ℂ y (ball (0 : ℂ) R))
    (hyU : MapsTo y (ball (0 : ℂ) R) U) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun t => Φ t (y t))
      ((G.comp (F β) / (F β).derivative).eval (Φ β (y β)) + deriv (Φ β) (y β) * deriv y β) β := by
  apply parameter_chain_rule Φ (fun t z => (G.comp (F t) / (F t).derivative).eval (Φ t z))
    (ball (0 : ℂ) R) U isOpen_ball hU han _ (fun t ht z hz => hflow z hz t ht)
    (general_source_velocity_bound n hn G F Φ U R D hF hcoeff hbound) y hy hyU β hβ
  intro t ht
  exact (AnalyticOnNhd.eval_polynomial (G.comp (F t) / (F t).derivative)).comp
    (han t ht) (mapsTo_univ _ _)
end EHP
