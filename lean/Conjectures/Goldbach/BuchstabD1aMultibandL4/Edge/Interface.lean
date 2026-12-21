import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic

/- The comparison sequence on the prime variable. The four alternatives
   are stated in terms of actual primes, without a squarefree convention. -/
noncomputable section
namespace L4Edge
open Finset Filter

def delta : ℝ := 1/100000
def span (m : ℝ) : ℝ := 3*m - 1 + delta
def floorExp (m : ℝ) : ℝ := 1 - 2*m - delta
def pivot (m : ℝ) : ℝ := m - 2*span m/3
def rate (m t : ℝ) : ℝ := max 0 (2*(t-pivot m)/span m)
def expo (N q : ℕ) : ℝ := Real.log q / Real.log N

def Support (N : ℕ) (m : ℝ) (n : ℕ) (v : ℝ) : Prop :=
  v ≤ 0 ∨
  (n.Prime ∧ v ≤ 1) ∨
  (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q*r ∧
      pivot m ≤ expo N q ∧ expo N q < m ∧ v ≤ rate m (expo N q)) ∨
  (∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ n = q*r*s ∧
      q ≤ r ∧ r ≤ s ∧ floorExp m ≤ expo N q ∧ expo N s < m ∧
      v ≤ rate m (expo N q) + rate m (expo N r) + rate m (expo N s) - 2) ∨
  (∃ q : ℕ, q.Prime ∧ floorExp m ≤ expo N q ∧ q^2 ∣ n ∧ v ≤ 5)

def Budget (m E : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ W : ℕ → ℝ,
    (∀ n ∈ range N, Support N m n (W n)) →
    (∑ n ∈ range N, W n) ≤ (1+E+ε) * N / Real.log N

end L4Edge
end
