import Conjectures.Erdos.P114.M0192
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (_hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)
end EHP
