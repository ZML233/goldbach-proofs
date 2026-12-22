import Mathlib
import Conjectures.Goldbach.RoughSelbergWeightTransfer
import Conjectures.Goldbach.RoughUniformSelbergDenominator

-- SelTr (cediric) and the uniform Selberg estimate (carl-joseph-lee).
noncomputable section
open Finset Filter
open scoped Classical
namespace QMix

def L (N : ℕ) := Real.log N
def A (N : ℕ) := 1 + Real.log (L N)
def Y (N : ℕ) := SelTr.S N * N / L N ^ 2
def P (N : ℕ) := (Ico 3 N).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ N ∧ p^2 ≤ N)
def I (N p : ℕ) := (Ico 1 N).filter (fun n : ℕ =>
      n.minFac = p ∧ p < n ∧ n.Coprime N ∧ Squarefree n ∧ (N-n).Prime)
def U (N : ℕ) (t : ℝ) (m : ℕ) :=
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * max (t - Real.log d / L N) 0
def W (N m : ℕ) := 1 + (max ((m.divisors.card:ℝ)-4) 0)^2 * A N^2 / Real.sqrt (L N)
def adm (N p : ℕ) (s : ℝ) := 0 ≤ s ∧ 2*s + Real.log p / L N ≤ 1/2
def rad (N : ℕ) (t : ℝ) := ⌊(N:ℝ)^t / L N^12⌋₊
def raw (M R d : ℕ) : ℝ := (ArithmeticFunction.moebius d:ℝ) * d.totient * SelTr.F M R d
def coeff (N p : ℕ) (t : ℝ) (d : ℕ) := SelTr.S (N*p) / L N * raw (N*p) (rad N t) d
def G (N p : ℕ) (t : ℝ) (n : ℕ) :=
  ∑ d ∈ SelTr.D (N*p) (rad N t), if p*d ∣ n then coeff N p t d else 0
def cost (N : ℕ) := A N^4 / Real.sqrt (L N)
def H (N : ℕ) := L N - 8 * Real.log (L N)

end QMix
