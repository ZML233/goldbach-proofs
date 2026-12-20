import Conjectures.Erdos.P114.M0332
import Conjectures.Erdos.P114.M0330
section
noncomputable section
open Polynomial Metric Set
namespace EHP
theorem exists_polynomial_target_flow (G : ℂ[X]) (hG : G ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (B : ℝ) (hB : 0 ≤ B)
    (hbounded : ∀ z ∈ U, ‖z‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ g : ℂ → ℂ → ℂ,
      (∀ z ∈ U, g 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => g s z) (G.eval (g t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (g t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (g t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖g t z - z‖ ≤ M * ‖t‖) := by
  obtain ⟨R, hR, M, hM, g, hg0, hg, hga, hgi, hgd, _, hclose⟩ :=
    exists_regular_rational_flow G 1 hG U hU (by intro z _; simp)
      (max B 1) (hB.trans (le_max_left _ _)) (by
        intro z hz
        simp only [eval_one, inv_one]
        exact norm_prod_le_iff.mpr ⟨(hbounded z hz).trans (le_max_left _ _),
          by simpa only [norm_one] using le_max_right B 1⟩)
  refine ⟨R, hR, M, hM, g, hg0, ?_, hga, hgi, hgd, hclose⟩
  intro z hz t ht
  simpa only [eval_one, div_one] using hg z hz t ht
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_general_target_deformation (n : ℕ) (hn : 2 ≤ n) (p G : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) (hG : G ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hUb : ∀ z ∈ U, ‖z‖ ≤ B) (hpU : ∀ z ∈ U, ‖p.eval z‖ ≤ A) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ D : ℝ,
    ∃ F : ℂ → ℂ[X], ∃ Φ g : ℂ → ℂ → ℂ,
      F 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n ∧ IsCentered (F t)) ∧
      (∀ j t, t ∈ ball (0 : ℂ) R → HasDerivAt (fun u => (F u).coeff j)
        ((targetRemainder G (F t)).coeff j) t) ∧
      (∀ z ∈ U, Φ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (Φ t) z ≠ 0) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, (F t).eval (Φ t z) = g t (p.eval z)) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z - z‖ ≤ M * ‖t‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z‖ ≤ D) ∧
      (∀ v ∈ ball (0 : ℂ) (A + 1), g 0 v = v) ∧
      (∀ v ∈ ball (0 : ℂ) (A + 1), ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => g u v) (G.eval (g t v)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) (ball (0 : ℂ) (A + 1))) := by
  obtain ⟨r₁, hr₁, F, hF0, hF, hdF⟩ := exists_local_polynomial_flow n hn G p hp hd hc
  obtain ⟨r₂, hr₂, _, _, g, hg0, hg, hga, _, _, _⟩ := exists_polynomial_target_flow G hG
    (ball (0 : ℂ) (A + 1)) isOpen_ball (A + 1) (by linarith)
    (fun v hv => by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hv).le)
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hr2 : r ≤ r₂ := min_le_right _ _
  have hFr : ∀ t ∈ ball (0 : ℂ) r, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => ⟨(hF t (ball_subset_ball hr1 ht)).1, (hF t (ball_subset_ball hr1 ht)).2.1⟩
  obtain ⟨R, hR, hRr, M, hM, C, _, D, Φ, hΦ0, hΦ, hΦc, hΦi, hΦlower, hΦclose, hΦb⟩ :=
    exists_uniform_polynomial_source_flow n hn G F r hr hFr
      (fun j t ht => hdF j t (ball_subset_ball hr1 ht)) U B hB hUb
  have hR1 : R ≤ r₁ := hRr.trans hr1
  have hR2 : R ≤ r₂ := hRr.trans hr2
  have hFR : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => hFr t (ball_subset_ball hRr ht)
  have hdFR := fun j t ht => hdF j t (ball_subset_ball hR1 ht)
  have hpW : MapsTo (F 0).eval U (ball (0 : ℂ) (A + 1)) := by
    intro z hz
    rw [hF0]
    simpa only [mem_ball, dist_zero_right] using (hpU z hz).trans_lt (lt_add_one A)
  obtain ⟨hcomp, hΦa⟩ := polynomial_source_analytic_of_target_flow n hn G F Φ g R hR
    U (ball (0 : ℂ) (A + 1)) hU hFR hdFR hΦ0 hΦ hΦc hΦi hpW hg0
    (fun v hv t ht => hg v hv t (ball_subset_ball hR2 ht))
    (fun t ht => hga t (ball_subset_ball hR2 ht))
  refine ⟨R, hR, M, hM, D, F, Φ, g, hF0,
    (fun t ht => hF t (ball_subset_ball hR1 ht)), hdFR, hΦ0, hΦ, hΦa, hΦi, ?_,
    (by simpa only [hF0] using hcomp), hΦclose, hΦb, hg0,
    (fun v hv t ht => hg v hv t (ball_subset_ball hR2 ht)),
    (fun t ht => hga t (ball_subset_ball hR2 ht))⟩
  intro t ht z hz
  exact derivative_ne_zero_of_lower_lipschitz (Φ t) U hU C z (deriv (Φ t) z) hz
    (hΦa t ht z hz).differentiableAt.hasDerivAt (fun w hw => hΦlower t ht w hw z hz)
end EHP
end
end
