import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat

namespace Drift.Windows

open Finset

/-- Logarithmic mass in each reduced residue class, with an absolute error. -/
def AP (y H Q E : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ Q → ∀ a : ℕ, a.Coprime q →
    |(∑ p ∈ (Ioc y (y+H)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]),
        Real.log p) - (H:ℝ) / (q.totient:ℝ)| ≤ (E:ℝ)

/-- A common top coordinate for a family of translated windows. -/
def Family (M L H Q E : ℕ) : Prop :=
  ∀ D : ℕ → Finset ℤ, (∀ i ≤ L, (D i).card ≤ L^2 ∧ ∀ d ∈ D i, d.natAbs ≤ M/4) →
    ∃ T ∈ Ico (M*2^L) (2*M*2^L), ∀ i ≤ L, ∀ d ∈ D i,
      AP (((T / 2^(L-i) : ℕ) : ℤ) + d).toNat H Q E

end Drift.Windows
