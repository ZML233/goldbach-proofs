import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomVarLipProdMk : (by classical exact ∀ {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {x : X} {f : X → Y} {p : X → Z}, (∃ s ∈ nhds x, ∃ K : NNReal, LipschitzOnWith K f s) → (∃ t ∈ nhds x, ∃ L : NNReal, LipschitzOnWith L p t) → ∃ u ∈ nhds x, ∃ M : NNReal, LipschitzOnWith M (fun y => (f y, p y)) u) := by
  intro X Y Z _ _ _ x f p hf hp
  rcases hf with ⟨s, hs, K, hK⟩
  rcases hp with ⟨t, ht, L, hL⟩
  refine ⟨s ∩ t, Filter.inter_mem hs ht, max K L, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  rw [Prod.dist_eq]
  have hKa : dist (f a) (f b) ≤ (K : ℝ) * dist a b := hK.dist_le_mul a ha.1 b hb.1
  have hLb : dist (p a) (p b) ≤ (L : ℝ) * dist a b := hL.dist_le_mul a ha.2 b hb.2
  have hKmax : (K : ℝ) ≤ ((max K L : NNReal) : ℝ) := by exact_mod_cast le_max_left K L
  have hLmax : (L : ℝ) ≤ ((max K L : NNReal) : ℝ) := by exact_mod_cast le_max_right K L
  apply max_le
  · exact le_trans hKa (mul_le_mul_of_nonneg_right hKmax dist_nonneg)
  · exact le_trans hLb (mul_le_mul_of_nonneg_right hLmax dist_nonneg)
