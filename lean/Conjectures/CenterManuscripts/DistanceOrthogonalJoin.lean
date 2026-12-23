import Mathlib

theorem Conjectures.CenterManuscripts.DistanceOrthogonalJoin : (by
  classical
  exact ∀ (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin m)), dist (WithLp.toLp 2 (p, (0 : EuclideanSpace ℝ (Fin m)))) (WithLp.toLp 2 (0, q)) ^ 2 = ‖p‖^2 + ‖q‖^2) := by
  intro m p q
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  change ‖p - 0‖ ^ 2 + ‖0 - q‖ ^ 2 = _
  simp
