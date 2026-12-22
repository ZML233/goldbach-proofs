import Conjectures.Goldbach.RoughReflectedGcdAndSquareTail
import Conjectures.Goldbach.RoughUniformSelbergDenominator
import Conjectures.Goldbach.RoughTwoSidedSiftedDivisorTransfer
import Conjectures.Goldbach.RoughMaskedRelativeBrunSieve
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

noncomputable section
open Finset
open scoped Classical
namespace QCov

-- Public sieve inputs Masked and TS by zcxiaobao. ReflectedTail and DenEuler by carl-joseph-lee.
def twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
def L (N : ℕ) := Real.log N
def A (N : ℕ) := 1 + L N
def φ (N : ℕ) := (N.totient:ℝ) / N
def S (N : ℕ) := 2 * twin * (∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
  ((p:ℝ)-1) / ((p:ℝ)-2))
def z (N : ℕ) (η : ℝ) := (N:ℝ)^η
def X (N : ℕ) (η : ℝ) := (N:ℝ)^Real.sqrt η
def δ (η : ℝ) := Real.exp (-(1 / (16 * Real.sqrt η)))
def E (N : ℕ) (η : ℝ) := (N.divisors.card:ℝ) / (N:ℝ)^(2*Real.sqrt η)
def m (N : ℕ) (η : ℝ) := ∏ p ∈ Masked.P N η, p
def v (N : ℕ) (η : ℝ) := ∏ p ∈ Masked.P N η, (1 - 1/(p:ℝ))
def T (N : ℕ) (η : ℝ) := φ N * v N η
def ok (N : ℕ) (η : ℝ) (n : ℕ) := n.Coprime N ∧ Squarefree n ∧
  ∀ p ∈ n.primeFactors, z N η ≤ (p:ℝ)
def D (N : ℕ) (η : ℝ) (R : ℕ) := (Icc 1 R).filter (ok N η)
def M (N : ℕ) (η : ℝ) (d : ℕ) := L N / N *
  (((Ico 1 N).filter (fun n => ok N η n ∧ d ∣ n)).card : ℝ)
def F (N : ℕ) (η : ℝ) (d : ℕ) := L N * T N η / d
def H (N : ℕ) (η : ℝ) (l r d q : ℕ) :=
  (((Ico l r).filter (fun n =>
    ok N η n ∧ ok N η (N-n) ∧ d ∣ n ∧ q ∣ N-n)).card : ℝ)
def B (N : ℕ) (η : ℝ) := 2 ≤ N ∧ Even N ∧ 0 < η ∧ η ≤ 1/10000
def adm (N : ℕ) (η : ℝ) (U V : ℕ) := 1 ≤ U ∧ 1 ≤ V ∧
  (U:ℝ)*V ≤ (N:ℝ)^(1-4*Real.sqrt η)
def mean (M : ℕ) (b : ℕ → ℝ) := ∑ d ∈ M.divisors, b d / d
def masks (N : ℕ) (η C : ℝ) (b e : ℕ → ℝ) :=
  let M := m N η
  (∀ d ∈ M.divisors, 0 ≤ TS.row M.divisors b d - TS.H M d ∧
    TS.row M.divisors b d - TS.H M d ≤ TS.row M.divisors e d) ∧
  TS.W M ≤ TS.avg M b ∧ TS.avg M b ≤ (1 + C * δ η)*TS.W M ∧
  TS.avg M e ≤ C * δ η * TS.W M ∧
  v N η ≤ mean M b ∧ mean M b ≤ (1 + C * δ η)*v N η ∧
  mean M e ≤ C * δ η * v N η ∧
  TS.size M b ≤ X N η ∧ TS.size M e ≤ C * A N * X N η

end QCov
