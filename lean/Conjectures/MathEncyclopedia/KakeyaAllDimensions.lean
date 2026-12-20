import Mathlib
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part112

noncomputable section KakeyaAllDimensionsBridge

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem unitSegment_subset_affineSegment {n : ℕ}
    (a v : EuclideanSpace ℝ (Fin n)) :
    OAI.OMeasureTheory.Kakeya.unitSegment v (a + (1 / 2 : ℝ) • v) ⊆
      affineSegment ℝ a (a + v) := by
  rintro y ⟨t, ⟨ht1, ht2⟩, rfl⟩
  refine ⟨t + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem ball_subset_affineSegment_dim_one
    (a v : EuclideanSpace ℝ (Fin 1)) (hv : v = EuclideanSpace.single 0 1) :
    Metric.ball (a + (1 / 2 : ℝ) • v) (1 / 4 : ℝ) ⊆ affineSegment ℝ a (a + v) := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hcoord : |y 0 - (a 0 + 1 / 2)| ≤ ‖y - (a + (1 / 2 : ℝ) • v)‖ := by
    have h := PiLp.norm_apply_le (p := (2 : ENNReal)) (y - (a + (1 / 2 : ℝ) • v)) 0
    simpa [hv, Real.norm_eq_abs] using h
  have habs : |y 0 - (a 0 + 1 / 2)| < 1 / 4 := lt_of_le_of_lt hcoord hy
  rw [abs_lt] at habs
  refine ⟨y 0 - a 0, ⟨by linarith, by linarith⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  ext i
  fin_cases i
  simp [hv]
  ring

end KakeyaAllDimensionsBridge

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem Conjectures.MathEncyclopedia.KakeyaAllDimensions : (by
  classical
  exact
    ∀ n : ℕ, 0 < n → ∀ S : Set (EuclideanSpace ℝ (Fin n)), (∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a+v) ⊆ S) → dimH S = n) := by
  classical
  intro n hn S hS
  by_cases hn2 : 2 ≤ n
  · refine OAI.OMeasureTheory.Kakeya.kakeya n hn2 S ?_
    intro ω hω
    obtain ⟨a, ha⟩ := hS ω hω
    exact ⟨a + (1 / 2 : ℝ) • ω, (unitSegment_subset_affineSegment a ω).trans ha⟩
  · have hn1 : n = 1 := by omega
    subst hn1
    apply le_antisymm
    · calc
        dimH S ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := dimH_mono (Set.subset_univ S)
        _ = ((1 : ℕ) : ENNReal) := by
          rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    · let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have hv_norm : ‖v‖ = 1 := by simp [v]
      obtain ⟨a, ha⟩ := hS v hv_norm
      have hball : Metric.ball (a + (1 / 2 : ℝ) • v) (1 / 4 : ℝ) ⊆ S :=
        (ball_subset_affineSegment_dim_one a v rfl).trans ha
      calc
        ((1 : ℕ) : ENNReal) = dimH (Metric.ball (a + (1 / 2 : ℝ) • v) (1 / 4 : ℝ)) := by
          rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4)),
            finrank_euclideanSpace_fin]
        _ ≤ dimH S := dimH_mono hball
