import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.Hpz61aOmit : (by
  classical
  exact
    ∀ (m k : ℕ) (U : Finset ℕ) (a : Fin m → ℕ) (w : Fin m → ℚ),
      (∑ x ∈ U, (∑ i : Fin m, if a i = x then 0 else w i)^k) =
        ∑ f : Fin k → Fin m, (∏ j, w (f j)) *
          (((U \ Finset.univ.image (fun j => a (f j))).card) : ℚ)) := by
  classical
  intro m k U a w
  simp only [Fintype.sum_pow]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun f _ => ?_
  let D := univ.image (fun j => a (f j))
  calc
    _ = ∑ x ∈ U, if x ∉ D then (∏ j, w (f j)) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ D
      · rw [ite_eq_right (not_not.mpr hx)]
        obtain ⟨j, hj, h⟩ := mem_image.mp hx
        exact prod_eq_zero hj (by simp [h])
      · rw [ite_eq_left hx]
        refine prod_congr rfl fun j hj => ite_eq_right ?_
        exact fun he => hx (mem_image.mpr ⟨j, hj, he⟩)
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have he : U.filter (fun x => x ∉ D) = U \ D := by ext; simp
      rw [he]
