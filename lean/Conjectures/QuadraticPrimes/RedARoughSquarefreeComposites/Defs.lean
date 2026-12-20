import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree

namespace Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites

structure RawPairWitness (X n p m q : ℕ) : Prop where
  hXn : X < n
  hn2X : n ≤ 2 * X
  heven : Even n
  hp : p.Prime
  hm1 : 1 < m
  heq : n ^ 2 + 1 = p * m
  hsf : Squarefree (n ^ 2 + 1)
  hlarge : n ^ 1323 < p ^ 1000
  hq : q.Prime
  hqm : q ∣ m
  hnq5 : n < q ^ 5
  hq4X : q ^ 4 < X

def RawPair1323 : Prop :=
  ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ, RawPairWitness X n p m q

end Conjectures.QuadraticPrimes.RedARoughSquarefreeComposites
