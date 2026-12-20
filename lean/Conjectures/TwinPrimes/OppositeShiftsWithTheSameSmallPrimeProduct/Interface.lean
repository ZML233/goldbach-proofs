import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Assembly

open Filter Finset Topology KcShiftP71 KcShiftP71.TypeI

namespace OppositeT75

def Vaughan75 : Prop :=
  ∀ m : ℕ, 1000000000000 ≤ m → ∀ N : ℤ, N = -2 ∨ N = 2 →
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ l : ℕ → ℝ,
    (m:ℝ)/2 * Real.log (Real.log x) ≤ l 1 →
    l m ≤ (Real.log x)^((1:ℝ)/1000) →
    (∀ i : ℕ, 1 ≤ i → i < m → 7*l i ≤ l (i+1)) →
    ∀ A Q : Finset ℕ, A ⊆ Aset71 m l →
      (∀ q ∈ Q, q.Coprime 2 ∧ 1 ≤ q ∧ (q : ℝ) ≤ x + 2) →
      (∀ a ∈ A, ∀ q ∈ Q, 4*x^(3/4:ℝ) ≤ (a:ℝ)*q + N ∧ (a:ℝ)*q + N ≤ x) →
    let z := Real.exp ((Real.log x) ^ (7/8:ℝ))
    let U := x ^ (1/10:ℝ)
    |(∑ a ∈ A, ∑ q ∈ Q, if Nat.Prime (nq N a q) then Real.log (nq N a q : ℝ) else 0)
     - ∑ a ∈ A, ∑ q ∈ Q, Phi z U U (nq N a q)| ≤ D * x * (Real.log x) ^ (-(10:ℝ))

end OppositeT75
