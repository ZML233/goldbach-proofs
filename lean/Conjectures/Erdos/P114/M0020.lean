import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
open Finset
namespace EHP
def sliceHeightTail {K : Type*} [Semiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j), ((l+1+j).choose j : K)*B (l+1+j)*H^(l+1)
def derivativeSliceCaps {K : Type*} [Field K] (m : ℕ) (caps : ℕ → K) (j : ℕ) : K :=
  ((j+1 : ℕ) : K) / ((m+1 : ℕ) : K) * caps (j+1)
def sliceProductTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := derivativeSliceCaps m caps
  let D := S/((m+1 : ℕ) : K) - sliceHeightTail m 0 B H
  let A := B 1 + sliceHeightTail m 1 B H
  let Z := 2*(B 2 + sliceHeightTail m 2 B H)
  0 < X ∧ 0 < D ∧ (A^2/D+Z)^m < (m:K)^m*X^2*D^(m-2)
end EHP
