import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def tameSelmerRow {I : Type*} [DecidableEq I] (i : I) (e μ : ZMod 3)
    (χ : I → ZMod 3) (j : I) : ZMod 3 :=
  if j = i then -(μ / e) else χ j

theorem tameSelmerRow_eval_eq_zero_iff {I : Type*} [Fintype I] [DecidableEq I]
    (i : I) {e : ZMod 3} (he : e ≠ 0) (μ : ZMod 3) (χ x : I → ZMod 3) :
    (∑ j, tameSelmerRow i e μ χ j * x j) = 0 ↔
      e * (∑ j ∈ Finset.univ.erase i, χ j * x j) = μ * x i := by
  have hsum :
      (∑ j ∈ Finset.univ.erase i, tameSelmerRow i e μ χ j * x j) =
        ∑ j ∈ Finset.univ.erase i, χ j * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [tameSelmerRow, ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hsum]
  have hii : tameSelmerRow i e μ χ i = -(μ / e) := by simp [tameSelmerRow]
  rw [hii, neg_mul, ← sub_eq_add_neg]
  rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff he, mul_comm _ e]

end OEIS.A060748
