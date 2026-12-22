import Mathlib

theorem Conjectures.Bsd.ClosureEulerAdd : (by classical exact ∀ {K : Type*} [DivisionRing K] (U : ℕ → Type*) (V : ℕ → Type*) (W : ℕ → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, FiniteDimensional K (W i)] (n : ℕ), (∀ i ≥ n, Subsingleton (U i)) → (∀ i ≥ n, Subsingleton (V i)) → (∀ i ≥ n, Subsingleton (W i)) → ∀ (f : ∀ i, U i →ₗ[K] V i) (g : ∀ i, V i →ₗ[K] W i) (h : ∀ i, W i →ₗ[K] U (i + 1)), Function.Injective (f 0) → (∀ i, LinearMap.range (f i) = LinearMap.ker (g i)) → (∀ i, LinearMap.range (g i) = LinearMap.ker (h i)) → (∀ i, LinearMap.range (h i) = LinearMap.ker (f (i + 1))) → (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (Module.finrank K (V i) : ℝ)) = (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (Module.finrank K (U i) : ℝ)) + (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (Module.finrank K (W i) : ℝ))) := by
  intro K _ U V W _ _ _ _ _ _ _ _ _ n hU _ _ f g h h0 hf hg hh
  let P (i : ℕ) := (-1 : ℝ)^i * Module.finrank K (LinearMap.ker (f i))
  have p0 : P 0 = 0 := by simp [P, LinearMap.ker_eq_bot.mpr h0]
  have pn : P n = 0 := by
    have : Subsingleton (U n) := hU n le_rfl
    simp [P, Module.finrank_zero_of_subsingleton]
  apply sub_eq_zero.mp
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, (P (i+1) - P i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold P
      rw [← (f i).finrank_range_add_finrank_ker, ← (g i).finrank_range_add_finrank_ker,
        ← (h i).finrank_range_add_finrank_ker, hf, hg, hh, pow_succ]
      push_cast
      ring
    _ = 0 := by rw [Finset.sum_range_sub, p0, pn, sub_zero]
