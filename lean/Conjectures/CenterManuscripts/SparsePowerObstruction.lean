import Mathlib

theorem Conjectures.CenterManuscripts.SparsePowerObstruction :
    (by
  classical
  exact ∀ (K : Type) [Field K] (v : K → ℤ) (x : K) (d : ℕ), 0 < d →
    (∀ y : K, y ≠ 0 → v (y^d) = (d:ℤ)*v y) → x ≠ 0 → ¬ (d:ℤ) ∣ v x →
    ¬ ∃ y : K, x = y^d) := by
  classical
  intro K _ v x d hd hv hx hnd h
  rcases h with ⟨y, rfl⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hx
    omega
  exact hnd ⟨v y, hv y hy⟩
