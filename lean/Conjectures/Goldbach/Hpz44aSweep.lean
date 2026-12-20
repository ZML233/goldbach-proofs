import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz44aSweep : (by
  classical
  exact
    ∀ (T : Finset ℤ) (w : ℤ → ℚ) (a b h : ℤ),
      a ≤ b → 0 ≤ h → (∀ x ∈ T, 0 ≤ w x) →
      let C := fun t => T.filter (fun x => x < t ∧ t ≤ x+h)
      let I := Finset.Ico a b
      let D := T.filter (fun x => ¬ (x ∈ I ↔ x+h ∈ I))
      let W := fun S : Finset ℤ => ∑ x ∈ S, w x
      W D + 2 * W (C a ∩ C b) = W (C a) + W (C b)) := by
  classical
  intro T w a b h ha hh _ C I D W
  have eq : C a ∩ C b = T.filter (fun x => x < a ∧ a ≤ x+h ∧ x < b ∧ b ≤ x+h) := by
    ext x
    simp only [C,mem_inter,mem_filter]
    tauto
  rw [eq]
  simp only [W,D,I,C,sum_filter,mem_Ico,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  split_ifs <;> first | omega | ring
