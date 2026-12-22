import Mathlib

/- Bound tent-weighted higher prime powers by the Chebyshev difference. -/

section
theorem Conjectures.Goldbach.FerrNextTentHigherPowerMass : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let W := fun k : ℕ => ((min k (N-k) : ℕ) : ℝ) / (N:ℝ)
    let P := fun k : ℕ => if k.Prime then Real.log (k:ℝ) else 0
    let L := fun k : ℕ => ArithmeticFunction.vonMangoldt k
    (∑ k ∈ Finset.range N, W k * |L k - P k|) ≤ C * Real.sqrt (N:ℝ)) := by

  classical
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|+1, by positivity, ?_⟩
  intro N hN h4 _ W P L
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hw (k : ℕ) : W k ≤ 1 := by
    unfold W
    rw [div_le_iff₀ hn,one_mul]
    exact_mod_cast (min_le_right k (N-k)).trans (Nat.sub_le N k)
  refine le_trans ?_ ((hC (N:ℝ)).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (by linarith : |C| ≤ |C|+1)) (by positivity)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter]
  have hs : Finset.range N ⊆ Finset.Iic N := fun k hk =>
    Finset.mem_Iic.mpr (Finset.mem_range.mp hk).le
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs ?_) ?_
  · intro k _ _
    exact mul_nonneg (by unfold W;positivity) (abs_nonneg _)
  rw [show Finset.Iic N = insert 0 (Finset.Ioc 0 N) by ext k;simp,
    Finset.sum_insert (by simp)]
  simp only [show W 0 = 0 by simp [W],zero_mul,zero_add]
  rw [Nat.floor_natCast]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast (Finset.mem_Ioc.mp hk).2
  by_cases hp : k.Prime
  · simp [P,L,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp [P,L,hp,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hw k)
end
