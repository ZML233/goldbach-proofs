import Mathlib

theorem Conjectures.AiFoundations.AttentionOffDiagonalSum : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ i, ((n:ℝ)-1)*g ≤ ∑ j, (D (Q i) (K i) - D (Q i) (K j))) := by
  intro n d hn hd Q K g D hQ hK h i
  have a : (∑ j : Fin n, if j = i then (0:ℝ) else g) ≤ ∑ j, (D (Q i) (K i) - D (Q i) (K j)) := by
    apply Finset.sum_le_sum
    intro j _
    split
    · next hj => subst j; simp
    · next hj => exact h i j (Ne.symm hj)
  have e : (∑ j : Fin n, if j = i then (0:ℝ) else g) = (n:ℝ)*g-g := by
    calc
      _ = ∑ j : Fin n, (g - if j = i then g else 0) := by
        exact Finset.sum_congr rfl fun j _ => by split <;> simp
      _ = _ := by simp [Finset.sum_sub_distrib]
  rw [e] at a
  linarith
