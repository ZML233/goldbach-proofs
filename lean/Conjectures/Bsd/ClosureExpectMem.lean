import Mathlib

-- Adapted from OpenAI math (Apache-2.0), OAI/NumberTheory/EllipticRank/Inv/Quote/Expect.lean
open scoped BigOperators
theorem Conjectures.Bsd.ClosureExpectMem : (by classical exact ∀ {ι : Type*} [Fintype ι] [Nonempty ι] {Y : Type*} {s : Set (Y → ℝ)}, Convex ℝ s → ∀ {f : ι → Y → ℝ}, (∀ i, f i ∈ s) → (Finset.univ.expect fun i => f i) ∈ s) := by
  intro ι _ _ Y s c f h
  have e : 𝔼 i, f i = ∑ i, (Fintype.card ι : ℝ)⁻¹ • f i := by
    ext y
    simp [Fintype.expect_eq_sum_div_card,← Finset.mul_sum,div_eq_inv_mul]
  have p : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [e]
  exact c.sum_mem (fun _ _ => inv_nonneg_of_nonneg p.le) (by simp [p.ne']) (fun i _ => h i)

