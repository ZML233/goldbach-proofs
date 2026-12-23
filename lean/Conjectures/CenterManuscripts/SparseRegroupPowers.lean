import Mathlib

theorem Conjectures.CenterManuscripts.SparseRegroupPowers :
    (by
  classical
  exact ∀ (I : Type) (s : Finset I) (x : I → ℂ) (e : I → ℕ) (d : ℕ),
    (∀ i ∈ s, d ∣ e i) → ∃ y : ℂ, (∏ i ∈ s, x i ^ e i) = y^d) := by
  classical
  intro I s x e d hd
  refine ⟨∏ i ∈ s, x i ^ (e i / d), ?_⟩
  symm
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← pow_mul]
  congr 1
  exact Nat.div_mul_cancel (hd i hi)
