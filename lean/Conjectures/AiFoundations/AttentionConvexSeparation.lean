import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.AiFoundations.AttentionConvexSeparation : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    0 ≤ g → ∀ i, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → w i = 0 → (∑ j, w j) = 1 →
    g^2 ≤ ∑ l, (K i l - ∑ j, w j * K j l)^2) := by
  intro n d _ _ Q K g
  dsimp only
  intro hq _ gap hg i w hw hw0 hw1
  let y := fun l => K i l - ∑ j, w j * K j l
  have h : g ≤ ∑ l, Q i l * y l := by
    calc
      g = ∑ j, w j * g := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ j, w j * ((∑ l, Q i l * K i l) - ∑ l, Q i l * K j l) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · subst j; simp [hw0]
        exact mul_le_mul_of_nonneg_left (gap i j hij) (hw j)
      _ = _ := by
        simp only [y, mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, hw1, one_mul]
        simp only [Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intros
        ring
  have hq' : (∑ l, (Q i l)^2) = 1 := by simpa only [sq] using hq i
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Q i) y
  rw [hq', one_mul] at cs
  exact (pow_le_pow_left₀ hg h 2).trans cs
