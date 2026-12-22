import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset
open scoped Classical
namespace Rhe
noncomputable section

def w (Q c a : ℕ) : ℝ :=
  (if a % Q = c % Q then 1 else 0) - (if a.Coprime Q then 1 else 0) / (Q.totient:ℝ)
def v (L H : ℕ) (f : ℕ → ℝ) :=
  |f H| + ∑ x ∈ Ico (L+1) H, |f (x+1) - f x|
def rect (Q c l h a b : ℕ) :=
  (((Icc l h).product (Icc a b)).filter (fun xy => (xy.1 * xy.2) % Q = c % Q)).card
def units (Q l h : ℕ) := ((Icc l h).filter (fun x => x.Coprime Q)).card
def Estimate (ε C : ℝ) := ∀ (Q c : ℕ), 0 < Q → c.Coprime Q →
    (∀ n a b : ℕ, n < Q →
      |(rect Q c 0 n a b:ℝ) - ((Icc a b).card:ℝ)*(units Q 0 n:ℝ)/Q| ≤
      C * (Q:ℝ)^((1/2:ℝ)+ε)) ∧ (∀ a b : ℕ, rect Q c 0 (Q-1) a b = units Q a b)

end
end Rhe
