import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx
def aa (A : ℕ) := (Ioc A (4*A)).filter Odd
def kg (Y : ℕ) := Icc 1 (2 * Y^300)
def mob (k : ℕ) := (ArithmeticFunction.moebius k : ℝ)
def term (n a k : ℕ) : ℝ := if k ∣ a ∧ k^16 ≤ n then mob k else 0
def tr (A b p q d k : ℕ) :=
  ∑ a ∈ aa A, atom d a * term (a*p + b*q) a k
def core (Y A b p q : ℕ) :=
  ∑ a ∈ aa A, x Y a * w ((a,b),(p,q))
def manyGoal : Prop := ∀ᶠ Y : ℕ in atTop, (Y:ℝ)^300 ≤ 10^8 * logN Y * (primesD Y).card ∧
 ∀ H : ℕ, Y ≤ H → H ≤ Y^4800 → (H:ℝ) ≤ 10^8 * logN Y * (pr H).card
end Mx
