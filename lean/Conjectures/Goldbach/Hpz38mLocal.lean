import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

open Finset
open scoped BigOperators

private lemma hpzpair (Q T : Finset ℤ) (i j : ℤ × ℤ) :
    (∑ t ∈ T, (if t-i.1+i.2 ∈ Q then 1 else 0 : ℕ) *
      (if t-j.1+j.2 ∈ Q then 1 else 0)) =
      (Q.filter (fun q => q+i.1-i.2 ∈ T ∧ q+i.1-i.2-j.1+j.2 ∈ Q)).card := by
  classical
  calc
    _ = (T.filter (fun t => t-i.1+i.2 ∈ Q ∧ t-j.1+j.2 ∈ Q)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hi : t-i.1+i.2 ∈ Q <;> by_cases hj : t-j.1+j.2 ∈ Q <;> simp [hi, hj]
    _ = _ := by
      apply Finset.card_bij (fun (t : ℤ) _ => t-i.1+i.2)
      · intro t ht
        obtain ⟨ht, hi, hj⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hi, by simpa only [show t-i.1+i.2+i.1-i.2 = t by omega] using And.intro ht hj⟩
      · intro a ha b hb h
        omega
      · intro q hq
        obtain ⟨hq, ht, hj⟩ := Finset.mem_filter.mp hq
        refine ⟨q+i.1-i.2, Finset.mem_filter.mpr ⟨ht, ?_, hj⟩, by omega⟩
        simpa only [show q+i.1-i.2-i.1+i.2 = q by omega] using hq

theorem Conjectures.Goldbach.Hpz38mLocal : (by
  classical
  exact
    ∀ (P Q T W : Finset ℤ),
      let I := P ×ˢ W
      let r := fun t : ℤ => (I.filter (fun i => t - i.1 + i.2 ∈ Q)).card
      (∑ t ∈ T, (r t)^2) =
        ∑ i ∈ I, ∑ j ∈ I, (Q.filter (fun q =>
          q+i.1-i.2 ∈ T ∧ q+i.1-i.2-j.1+j.2 ∈ Q)).card) := by
  classical
  intro P Q T W
  dsimp only
  simp_rw [Finset.card_filter (fun i : ℤ × ℤ => _), pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact hpzpair Q T i j
