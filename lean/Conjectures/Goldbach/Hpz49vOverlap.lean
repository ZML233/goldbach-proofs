import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

theorem Conjectures.Goldbach.Hpz49vOverlap : (by
  classical
  exact
    ∀ (T U : Finset ℕ) (H : ℕ → Finset ℕ),
      (∀ j ∈ T, (H j).card ≤ 6) →
      3 * (T.filter (fun j => (H j ∩ U).Nonempty)).card +
        (∑ j ∈ T, (H j ∩ U).card.choose 2) ≤
        3 * ∑ x ∈ U, (T.filter (fun j => x ∈ H j)).card) := by
  classical
  intro T U H hH6
  have hdouble :
      (∑ x ∈ U, (T.filter (fun j => x ∈ H j)).card) = ∑ j ∈ T, (H j ∩ U).card := by
    have h1 : ∀ x ∈ U, (T.filter (fun j => x ∈ H j)).card =
        ∑ j ∈ T, if x ∈ H j then 1 else 0 := fun x _ => by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : (H j ∩ U).card = (U.filter (fun x => x ∈ H j)).card := by
      congr 1
      ext x
      simp [Finset.mem_inter, Finset.mem_filter, and_comm]
    rw [h2, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hdouble]
  have hfilter : (T.filter (fun j => (H j ∩ U).Nonempty)).card =
      ∑ j ∈ T, if (H j ∩ U).Nonempty then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hfilter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hjT => ?_
  have hle6 : (H j ∩ U).card ≤ 6 :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) (hH6 j hjT)
  set c := (H j ∩ U).card with hc_def
  by_cases hne : (H j ∩ U).Nonempty
  · simp only [hne, ↓reduceIte, mul_one]
    have hpos : 0 < c := hc_def ▸ Finset.card_pos.mpr hne
    have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
    rcases hcases with h | h | h | h | h | h <;> rw [h] <;> decide
  · simp only [hne, ↓reduceIte, mul_zero, zero_add]
    have hc0 : c = 0 := by
      rw [hc_def, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      exact hne
    rw [hc0]
    decide
