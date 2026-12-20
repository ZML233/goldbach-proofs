import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Lattice.Fold

theorem Conjectures.Goldbach.Hps18sQuotaRelease : (by
  classical
  exact
    ∀ (T J : Finset ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ),
      let W := fun (F : Finset ℕ) (j : ℕ) => ∑ i ∈ F, a i j
      let ok := fun F : Finset ℕ => ∀ j ∈ J, W F j ≤ b j

      ¬ ok T → (∀ i ∈ T, ok (T.erase i)) →
      let D := J.sup (fun j => W T j - b j)
      (∀ i ∈ T, ∀ j ∈ J, W T j - b j ≤ a i j) ∧
        ∀ u : ℕ → ℕ, ((∀ j ∈ J, (∑ i ∈ T, (a i j - u i)) ≤ b j) ↔
          D ≤ ∑ i ∈ T, u i)) := by
  classical
  intro T J a b W ok _ h D
  constructor
  · intro i hi j hj
    have e : W T j = a i j + W (T.erase i) j :=
      (Finset.add_sum_erase T (fun x => a x j) hi).symm
    have hb : W (T.erase i) j ≤ b j := h i hi j hj
    omega
  · intro u
    constructor
    · intro hu
      apply Finset.sup_le
      intro j hj
      have he : W T j ≤ (∑ i ∈ T, (a i j - u i)) + ∑ i ∈ T, u i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun i _ => by omega)
      have hh := hu j hj
      omega
    · intro hd j hj
      have dj : W T j - b j ≤ D := Finset.le_sup (f := fun k => W T k - b k) hj
      by_cases all : ∀ i ∈ T, u i ≤ a i j
      · have he : (∑ i ∈ T, (a i j - u i)) + (∑ i ∈ T, u i) = W T j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (all i hi))
        omega
      · obtain ⟨i, hi⟩ := not_forall.mp all
        have hi' : i ∈ T := by
          by_contra hn
          exact hi (fun e => False.elim (hn e))
        have he : a i j < u i := Nat.lt_of_not_ge (fun e => hi (fun _ => e))
        rw [← Finset.add_sum_erase T (fun i => a i j - u i) hi',
          Nat.sub_eq_zero_of_le he.le, zero_add]
        exact le_trans (Finset.sum_le_sum (fun i _ => Nat.sub_le (a i j) (u i)))
          (h i hi' j hj)
