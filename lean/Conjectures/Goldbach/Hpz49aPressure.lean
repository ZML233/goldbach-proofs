import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Push

theorem Conjectures.Goldbach.Hpz49aPressure : (by
  classical
  exact
    ∀ (I S : Finset ℕ) (L A : ℕ → Finset ℕ) (w : ℕ → ℕ → ℤ)
        (t p : ℕ → ℤ) (c : ℕ → ℕ),
      (∀ i ∈ I, A i ⊆ L i ∧ L i ⊆ S) →
      (∀ x ∈ S, 0 ≤ p x ∧ (I.filter (fun i => x ∈ A i)).card ≤ c x) →
      (∑ i ∈ I, (t i * ((A i).card : ℤ) - ∑ x ∈ A i, w i x)) ≤
        (∑ x ∈ S, p x * (c x : ℤ)) + ∑ i ∈ I, ∑ x ∈ L i, max (t i - w i x - p x) 0) := by
  classical
  intro I S L A w t p c ha hp
  have inc : (∑ i ∈ I, ∑ x ∈ A i, p x) ≤ ∑ x ∈ S, p x * (c x : ℤ) := by
    have eq (i : ℕ) (hi : i ∈ I) : (∑ x ∈ A i, p x) = ∑ x ∈ S, if x ∈ A i then p x else 0 := by
      rw [← Finset.sum_filter]
      have sub := Finset.Subset.trans (ha i hi).1 (ha i hi).2
      have e : S.filter (fun x => x ∈ A i) = A i := by
        ext x
        exact Finset.mem_filter.trans ⟨fun z => z.2, fun h => ⟨sub h,h⟩⟩
      rw [e]
    rw [Finset.sum_congr rfl eq, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x hx
    rw [← Finset.sum_filter (fun i => x ∈ A i) (fun _ => p x), Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hp x hx).2) (hp x hx).1
  refine le_trans ?_ (add_le_add inc (le_refl _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have he : t i * ((A i).card : ℤ) = ∑ _x ∈ A i, t i := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [he, ← Finset.sum_sub_distrib]
  have hle : (∑ x ∈ A i, max (t i - w i x - p x) 0) ≤ ∑ x ∈ L i, max (t i - w i x - p x) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (ha i hi).1 (fun _ _ _ => le_max_right _ _)
  refine le_trans ?_ (add_le_add (le_refl _) hle)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x hx => by omega
