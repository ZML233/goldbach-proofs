import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Vmult
def α : ℝ := 47/100
def τ (t:ℕ) : ℝ := (t.divisors.card:ℝ)
def M (a:ℕ) : ℝ := (ArithmeticFunction.moebius a:ℝ)/(a:ℝ)
def F (f:ℝ→ℝ) (t:ℕ) (x:ℝ) :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Coprime t), M n * f (Real.log x - Real.log n)
def term (Z t:ℕ) := ∑ b ∈ Icc 1 Z, (ArithmeticFunction.vonMangoldt b:ℝ)/(b:ℝ) *
  (∑ a ∈ (Icc 1 Z).filter (fun a => t ∣ a*b), M a)
def mult (Z t:ℕ) := ∑ a ∈ (Icc 1 Z).filter (fun a => t ∣ a), M a
def wt (Z t:ℕ) := ((t:ℝ)/(Z:ℝ))^α
end Vmult
