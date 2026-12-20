import Conjectures.Erdos.P114.M0106
import Conjectures.Erdos.P114.M0035
import Conjectures.Erdos.P114.M0034
noncomputable section
open Metric Set Filter
open scoped Topology
namespace EHP
def compensatedSource (Φ χ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ := Φ t (χ (-t) z)
def compensatedVelocity (Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (Φ χ : ℂ → ℂ → ℂ) (t z : ℂ) : ℂ :=
  Q t (compensatedSource Φ χ t z) - deriv (Φ t) (χ (-t) z) * W (χ (-t) z)
theorem compensatedSource_hasDerivAt (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (R : ℝ)
    (hΦa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U)
    (hQa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Q t) univ)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (Q t (Φ t z)) t)
    (hb : ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧ ‖Q t (Φ t z)‖ ≤ Bg)
    (hχ : ∀ z ∈ V, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => χ u z) (W (χ t z)) t)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (χ t) V U)
    (z β : ℂ) (hz : z ∈ V) (hβ : β ∈ ball (0 : ℂ) R) :
    HasDerivAt (fun t => compensatedSource Φ χ t z)
      (compensatedVelocity Q W Φ χ β z) β := by
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hy (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      HasDerivAt (fun u => χ (-u) z) (-W (χ (-t) z)) t := by
    simpa only [mul_neg_one] using!
      (hχ z hz (-t) (hneg t ht)).comp t ((hasDerivAt_id t).neg)
  have hya : AnalyticOnNhd ℂ (fun t => χ (-t) z) (ball (0 : ℂ) R) :=
    DifferentiableOn.analyticOnNhd
      (fun t ht => (hy t ht).differentiableAt.differentiableWithinAt) isOpen_ball
  have H := parameter_chain_rule Φ (fun t w => Q t (Φ t w))
    (ball (0 : ℂ) R) U isOpen_ball hU hΦa
    (fun t ht => (hQa t ht).comp (hΦa t ht) (mapsTo_univ _ _))
    (fun t ht w hw => hΦ w hw t ht) hb
    (fun t => χ (-t) z) hya (fun t ht => hmap (-t) (hneg t ht) hz) β hβ
  simpa only [compensatedSource, compensatedVelocity, (hy β hβ).deriv,
    mul_neg, ← sub_eq_add_neg] using H
theorem compensatedSource_jacobian (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V) (R ρ B C : ℝ) (hρ : 0 < ρ)
    (hΦa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U)
    (hQa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Q t) univ)
    (hWa : AnalyticOnNhd ℂ W U)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) (Q t (Φ t z)) t)
    (hb : ∀ β ∈ ball (0 : ℂ) R, ∃ s ∈ 𝓝 β, ∃ Bf Bg : ℝ,
      ∀ t ∈ s, ∀ z ∈ U, ‖Φ t z‖ ≤ Bf ∧ ‖Q t (Φ t z)‖ ≤ Bg)
    (hχ : ∀ z ∈ V, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => χ u z) (W (χ t z)) t)
    (hχa : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (χ t) V)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (χ t) V U)
    (hbuffer : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, closedBall (χ t z) ρ ⊆ U)
    (hB : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ‖Φ t z‖ ≤ B)
    (hC : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, ‖W (χ t z)‖ ≤ C)
    (β z : ℂ) (hβ : β ∈ ball (0 : ℂ) R) (hz : z ∈ V) :
    HasDerivAt (fun t => deriv (compensatedSource Φ χ t) z)
      (deriv (compensatedVelocity Q W Φ χ β) z) β := by
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hf (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      AnalyticOnNhd ℂ (compensatedSource Φ χ t) V :=
    (hΦa t ht).comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))
  have hg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      AnalyticOnNhd ℂ (compensatedVelocity Q W Φ χ t) V := by
    exact ((hQa t ht).comp (hf t ht) (mapsTo_univ _ _)).sub
      (((hΦa t ht).deriv.comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))).mul
        (hWa.comp (hχa (-t) (hneg t ht)) (hmap (-t) (hneg t ht))))
  apply parameter_derivative_of_spatial_derivative
    (compensatedSource Φ χ) (compensatedVelocity Q W Φ χ)
    (ball (0 : ℂ) R) V isOpen_ball hV hf hg
    (fun t ht w hw => compensatedSource_hasDerivAt Φ χ Q W U V hU R hΦa hQa hΦ hb
      hχ hmap w t hw ht) _ β z hβ hz
  intro t ht
  obtain ⟨s, hs, _, Bg, hBg⟩ := hb t ht
  refine ⟨s ∩ ball (0 : ℂ) R, inter_mem hs (isOpen_ball.mem_nhds ht),
    Bg + (max B 0 / ρ) * max C 0, ?_⟩
  intro u hu w hw
  have hnu := hneg u hu.2
  have hJ := analytic_derivative_bound_on_buffer (Φ u) U (hΦa u hu.2) (max B 0) ρ hρ
    (fun x hx => (hB u hu.2 x hx).trans (le_max_left _ _)) (χ (-u) w)
    (hbuffer (-u) hnu w hw)
  have hW := (hC (-u) hnu w hw).trans (le_max_left C 0)
  calc
    ‖compensatedVelocity Q W Φ χ u w‖ ≤
        ‖Q u (Φ u (χ (-u) w))‖ + ‖deriv (Φ u) (χ (-u) w) * W (χ (-u) w)‖ :=
      norm_sub_le _ _
    _ ≤ Bg + (max B 0 / ρ) * max C 0 := by
      rw [norm_mul]
      exact add_le_add (hBg u hu.1 _ (hmap (-u) hnu hw)).2
        (mul_le_mul hJ hW (norm_nonneg _) (by positivity))
theorem compensatedSource_initial_jacobian (Φ χ : ℂ → ℂ → ℂ)
    (U V : Set ℂ) (_hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z) (hχ0 : ∀ z ∈ V, χ 0 z = z)
    (z : ℂ) (hz : z ∈ V) : deriv (compensatedSource Φ χ 0) z = 1 := by
  have he : compensatedSource Φ χ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [hV.mem_nhds hz] with w hw
    simp only [compensatedSource, neg_zero, hχ0 w hw, hΦ0 w (hVU hw), id_eq]
  exact he.deriv_eq.trans (hasDerivAt_id z).deriv
theorem compensatedVelocity_initial (Φ χ Q : ℂ → ℂ → ℂ) (W : ℂ → ℂ)
    (U V : Set ℂ) (hU : IsOpen U) (hVU : V ⊆ U)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z) (hχ0 : ∀ z ∈ V, χ 0 z = z)
    (z : ℂ) (hz : z ∈ V) :
    compensatedVelocity Q W Φ χ 0 z = Q 0 z - W z := by
  have he : Φ 0 =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds (hVU hz)] with w hw
    exact hΦ0 w hw
  have hJ : deriv (Φ 0) z = 1 := he.deriv_eq.trans (hasDerivAt_id z).deriv
  simp only [compensatedVelocity, compensatedSource, neg_zero, hχ0 z hz,
    hΦ0 z (hVU hz), hJ, one_mul]
end EHP
