import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/- Adapted from rousong010, goldbach-proofs PR 8253, revision 02aeabcce67d. -/

open scoped BigOperators

namespace GoldbachRousongNumerics

noncomputable def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0

def BmobrThm11Blanket : Prop :=
  ∀ (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq4 : q ≤ 10 ^ 4) (ha : a.Coprime q)
    (hx : (8 * 10 ^ 9 : ℝ) ≤ x),
        |psiAP x q a - x / (q.totient : ℝ)| < x / (840 * Real.log x)

theorem psiAP_nat (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ Finset.range (n + 1),
        if x % q = a % q then ArithmeticFunction.vonMangoldt x else 0 := by
  unfold psiAP
  rw [Nat.floor_natCast]

theorem psiAP_nat_filter (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x => x % q = a % q),
        ArithmeticFunction.vonMangoldt x := by
  rw [psiAP_nat, Finset.sum_filter]

end GoldbachRousongNumerics
