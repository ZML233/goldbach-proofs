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

theorem Conjectures.Goldbach.Hpz65vMirror : (by
  classical
  exact
    ∀ (T : Finset ℕ) (L R : ℕ), (∀ p ∈ T, 0 < p) →
      let P := fun U : Finset ℕ => (∏ p ∈ U, p)^2
      P T ≤ L * R →
      let K := fun m : ℕ => (T.powerset.filter fun U => P U ≤ m).card
      K L + K R = 2^T.card +
        (T.powerset.filter fun U => P U ≤ L ∧ P (T \ U) ≤ R).card) := by
  classical
  intro T L R _ P h K
  let A := T.powerset.filter fun U => P U ≤ L
  let B := T.powerset.filter fun U => P (T \ U) ≤ R
  have c : K R = B.card := by
    unfold K B
    apply Finset.card_bij (fun U _ => T \ U)
    · intro U hU
      obtain ⟨hUT,hR⟩ := Finset.mem_filter.mp hU
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
        by rwa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hUT)]⟩
    · intro U hU V hV eq
      have a := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have b := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
      simpa only [Finset.sdiff_sdiff_eq_self a,Finset.sdiff_sdiff_eq_self b] using
        congrArg (fun S => T \ S) eq
    · intro U hU
      obtain ⟨hUT,hR⟩ := Finset.mem_filter.mp hU
      exact ⟨T \ U,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,hR⟩,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hUT)⟩
  have cover : A ∪ B = T.powerset := by
    ext U
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with ha | hb
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp hb).1
    · intro hu
      by_cases e : P U ≤ L
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hu,e⟩))
      · have prod : P U * P (T \ U) = P T := by
          dsimp only [P]
          rw [Nat.mul_comm,← mul_pow,Finset.prod_sdiff (Finset.mem_powerset.mp hu)]
        apply Finset.mem_union.mpr
        right
        apply Finset.mem_filter.mpr
        refine ⟨hu,?_⟩
        by_contra! bad
        have lt := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge e) bad
        rw [prod] at lt
        exact (not_lt_of_ge h) lt
  have inter : A ∩ B = T.powerset.filter (fun U => P U ≤ L ∧ P (T \ U) ≤ R) := by
    ext
    simp [A,B,and_assoc,and_left_comm,and_comm]
  rw [c]
  change A.card + B.card = _
  rw [← Finset.card_union_add_card_inter,cover,inter,Finset.card_powerset]
