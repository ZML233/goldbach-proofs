import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz45sDistinct : (by
  classical
  exact
    ∀ (T : Finset ℕ) (g : ℕ → ℕ) (w b : ℕ → ℚ),
      (∀ i ∈ T, 0 ≤ w i ∧ (b i = 1 ∨ b i = -1)) →
      (∑ i ∈ T, ∑ j ∈ (T.erase i).filter (fun j => g j = g i),
        (w i * b i) * (w j * b j)) + (∑ i ∈ T, (w i)^2) =
        ∑ k ∈ T.image g, (∑ i ∈ T.filter (fun i => g i = k), w i * b i)^2) := by
  classical
  intro T g w b h
  have hmap : (T : Set ℕ).MapsTo g (T.image g) := fun i hi => Finset.mem_image_of_mem g hi
  rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro m _
  rw [sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have a := (Finset.mem_filter.mp hi).2
  have e : (T.erase i).filter (fun j => g j = g i) =
      (T.filter (fun j => g j = m)).erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_erase,a]
    grind
  rw [e,Finset.mul_sum]
  have d : (w i)^2 = (w i * b i) * (w i * b i) := by
    rcases (h i (Finset.mem_filter.mp hi).1).2 with t|t <;> rw [t] <;> ring
  rw [d]
  exact Finset.sum_erase_add _ (fun j => w i * b i * (w j * b j)) hi
