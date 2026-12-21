import Conjectures.Goldbach.LiLiuSevenFaceEnergyMinimum.WindowCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

namespace GoldbachClassSum

open GoldbachWindowCounts

/-- This finset is the closed central-third window, including both endpoints
when the division by 3 is exact. -/
def window (n : ℕ) : Finset ℕ := Finset.Ico ((n+2)/3) (2*n/3+1)

/-- The row is indexed by the prime p rather than by n-p. -/
def windowEnergy (n : ℕ) (row : ℕ → ℚ) : ℚ :=
  ∑ p ∈ window n, if p.Prime then (row p)^2 else 0

private theorem count_mul (n : ℕ) (t : List ℕ) (x : ℚ) :
    (centralCount n t : ℚ) * x =
      ∑ p ∈ window n, if p.Prime ∧ face n p = t then x else 0 := by
  simp only [centralCount, window, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.Prime ∧ face n p = t <;> simp [h]

/-- Every prime contributes to at most one exact class. Unselected rows
contribute nonnegative squares. -/
theorem selected_le_window (n : ℕ) (ts : Finset (List ℕ)) (v : List ℕ → ℚ)
    (row : ℕ → ℚ) (hrow : ∀ p ∈ window n, Nat.Prime p → face n p ∈ ts →
      row p = v (face n p)) :
    ∑ t ∈ ts, (centralCount n t : ℚ) * (v t)^2 ≤ windowEnergy n row := by
  simp_rw [count_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hprime : p.Prime
  · simp only [hprime, true_and, ite_true, Finset.sum_ite_eq]
    by_cases h : face n p ∈ ts
    · simp [h, hrow p hp hprime h]
    · simp [h, sq_nonneg]
  · simp [hprime]

def firstLabels : Finset (List ℕ) :=
  {[3], [5], [13], [3,5], [3,13], [5,13], [3,5,13]}

theorem first_class_lower (v : List ℕ → ℚ) (row : ℕ → ℚ)
    (hrow : ∀ p ∈ window 32768, Nat.Prime p → face 32768 p ∈ firstLabels →
      row p = v (face 32768 p)) :
    224*(v [3])^2 + 76*(v [5])^2 + 16*(v [13])^2 +
      68*(v [3,5])^2 + 26*(v [3,13])^2 + 14*(v [5,13])^2 + 4*(v [3,5,13])^2 ≤ windowEnergy 32768 row := by
  have hc := counts32768
  simp only [List.cons.injEq, and_true] at hc
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hc
  simpa [firstLabels, h1, h2, h3, h4, h5, h6, h7, add_assoc] using
    selected_le_window 32768 firstLabels v row hrow

def secondLabels : Finset (List ℕ) :=
  {[5], [7], [11], [5,7], [5,11], [7,11], [5,7,11]}

theorem second_class_lower (v : List ℕ → ℚ) (row : ℕ → ℚ)
    (hrow : ∀ p ∈ window 32772, Nat.Prime p → face 32772 p ∈ secondLabels →
      row p = v (face 32772 p)) :
    154*(v [5])^2 + 82*(v [7])^2 + 52*(v [11])^2 +
      33*(v [5,7])^2 + 20*(v [5,11])^2 + 10*(v [7,11])^2 + 4*(v [5,7,11])^2 ≤ windowEnergy 32772 row := by
  have hc := counts32772
  simp only [List.cons.injEq, and_true] at hc
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hc
  simpa [secondLabels, h1, h2, h3, h4, h5, h6, h7, add_assoc] using
    selected_le_window 32772 secondLabels v row hrow

end GoldbachClassSum
