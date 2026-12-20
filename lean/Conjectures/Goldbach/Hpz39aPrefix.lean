import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem Conjectures.Goldbach.Hpz39aPrefix : (by
  classical
  exact
    ∀ (P Q : Finset ℤ) (l u m : ℤ), l ≤ u → 0 < m →
      let B := fun p : ℤ => Q.filter (fun q => q % m = (-p) % m)
      ((P ×ˢ Q).filter (fun z => l ≤ z.1+z.2 ∧ z.1+z.2 ≤ u ∧ m ∣ z.1+z.2)).card +
        (∑ p ∈ P, ((B p).filter (fun q => q < l-p)).card) =
        ∑ p ∈ P, ((B p).filter (fun q => q ≤ u-p)).card) := by
  classical
  intro P Q l u m hlu _hm B
  have hmod : ∀ p q : ℤ, m ∣ p + q ↔ q % m = (-p) % m := by
    intro p q
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    have hEq : q - -p = p + q := by omega
    rw [hEq]
  simp only [B, Finset.filter_filter, Finset.card_filter, Finset.sum_product,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := hmod p q
  by_cases hq : q % m = (-p) % m
  · have hd : m ∣ p + q := h.mpr hq
    simp only [hq, hd, true_and, and_true]
    split_ifs <;> omega
  · have hd : ¬ m ∣ p + q := fun h' => hq (h.mp h')
    simp only [hq, hd, false_and, and_false, ↓reduceIte, add_zero]
