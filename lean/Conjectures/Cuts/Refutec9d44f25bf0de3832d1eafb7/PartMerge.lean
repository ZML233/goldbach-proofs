import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEnd

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem sum_le_allCost (Y : ℕ) (F : Finset E)
    (hF : ∀ e ∈ F, total e ∈ (Icc (Y^4800) (32*Y^4800)).filter Even ∧
      e ∈ goal (total e)) (u v : V → ℝ) :
    (∑ e ∈ F, mass e * err u v e) ≤ allCost Y u v := by
  rw [← sum_fiberwise_of_maps_to (g := total) (fun e he => (hF e he).1)]
  unfold allCost
  refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro e he
    obtain ⟨heF, rfl⟩ := mem_filter.mp he
    exact (hF e heF).2
  · intro e _ _
    exact mul_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
      (abs_nonneg _)

theorem merge (hs : scalesGoal) (hd : disjointSliceGoal) (hl : legalGoal) (hb : sizeEdgesGoal) :
 ∀ᶠ k : ℕ in atTop, ∀ u v : V → ℝ,
 (∑ i ∈ range k, ∑ j ∈ range k, slice (ax k i) (bx k j) (px k i) (qx k j) u v) ≤ allCost (8^k) u v := by
  have hpow : Tendsto (fun k : ℕ => (8 : ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [eventually_ge_atTop 20, hpow.eventually hl] with k hk hlegal
  intro u v
  let indices := range k ×ˢ range k
  let family := fun ij : ℕ × ℕ =>
    edges (ax k ij.1) (bx k ij.2) (px k ij.1) (qx k ij.2)
  have hdisj : Set.PairwiseDisjoint (↑indices) family := by
    intro i _ j _ hne
    exact hd (k := k) hne
  calc
    _ = ∑ e ∈ indices.biUnion family, mass e * err u v e := by
      rw [sum_biUnion hdisj, Finset.sum_product]
      rfl
    _ ≤ allCost (8^k) u v := by
      apply sum_le_allCost
      intro e he
      obtain ⟨⟨i, j⟩, hij, hedge⟩ := mem_biUnion.mp he
      obtain ⟨hi, hj⟩ := mem_product.mp hij
      have hscale := hs hk (mem_range.mp hi) (mem_range.mp hj)
      obtain ⟨_, hlo, hhi, _⟩ := (hb hscale).2.2 e hedge
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, (mem_filter.mp hedge).2⟩,
        hlegal _ _ _ _ hscale e hedge⟩

end Mx
