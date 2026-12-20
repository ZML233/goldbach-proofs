import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Drift

/-- Realization of the common residue conditions and all prescribed least
factors at once. The two coordinates need not have the same residue. -/
def Realizable (t : ℕ) : Prop :=
  let W := 2^(t^2)
  let M := 2^(256*t^2)
  ∀ (S : Finset ℕ) (p v : ℕ → ℕ), S.card ≤ W*t^5 →
    (∀ y ∈ S, y ≤ M^2 ∧ y % 2 = 1 ∧ Nat.Coprime y 105) →
    (∀ y ∈ S, (p y).Prime ∧ M/2 ≤ p y ∧ p y ≤ M^2) →
    Set.InjOn p (↑S : Set ℕ) →
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → ¬ y ≡ z [MOD p y]) →
    (∀ q : ℕ, q.Prime → q ≤ W*t^10 → (∀ y ∈ S, ¬ q ∣ v q + y) ∧ (q ≤ 7 → v q = 0)) →
    ∃ n X : ℕ, 16384 ≤ n ∧ Even n ∧ 105 ∣ n ∧ 210 ∣ X ∧
      4*M^2 ≤ X ∧ X+4*M^2 ≤ n ∧ Nat.log 2 n ≤ 2^(10*t^2) ∧
      ∀ y ∈ S, Nat.minFac (X+y) = p y ∧ Nat.minFac (n-(X+y)) = p y

end Drift
