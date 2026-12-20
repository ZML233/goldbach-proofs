import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Hpz45mCorners : (by
  classical
  exact
    ∀ (T : Finset ℕ) (x y : ℕ → ℤ),
      (∀ i ∈ T, (x i = 0 ∨ x i = 1) ∧ (y i = 0 ∨ y i = 1)) →
      ∃ a b c : Fin 4 → ℤ,
        (∀ j, (a j = 1 ∨ a j = -1) ∧ (b j = 1 ∨ b j = -1)) ∧
        ∀ i ∈ T, (Finset.univ.filter (fun j : Fin 4 =>
          ¬ (c j ≤ a j * x i + b j * y i ↔ x i ≠ y i))).card = 1) := by
  classical
  intro T x y h
  refine ⟨fun j => if j.val = 0 ∨ j.val = 2 then 1 else -1,
    fun j => if j.val = 0 ∨ j.val = 3 then 1 else -1,
    fun j => if j.val = 1 then -1 else 1, ?_, ?_⟩
  · decide
  · intro i hi
    rcases h i hi with ⟨hx|hx,hy|hy⟩ <;> rw [hx,hy] <;> decide
