import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Prefix
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovBasic

noncomputable section
open Finset Filter
open scoped Classical
namespace QSgn

open QCov

def σ (η : ℝ) := 1/2 - Real.sqrt η
def Rng (N U : ℕ) (η : ℝ) := 1 ≤ U ∧ (U:ℝ) ≤ (N:ℝ)^(1/2-2*Real.sqrt η)
def Zsum (N l r : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) := ∑ n ∈ Ico l r, Z N ξ w n
def Zap (N l r q : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  ∑ n ∈ Ico l r, if q ∣ N-n then Z N ξ w n else 0
def smooth (N : ℕ) (η : ℝ) (l r d : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  ∑ n ∈ Ico l r, if d ∣ N-n then TS.H (m N η) (N-n) * Z N ξ w n else 0
def tgt (N : ℕ) (η : ℝ) (l r d : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  ∑ n ∈ (Ico l r).filter (fun n => ok N η (N-n) ∧ d ∣ N-n), Z N ξ w n
def base (N : ℕ) (η : ℝ) (d : ℕ) := TS.W (m N η) / d.totient
def coeff (N : ℕ) (η : ℝ) (d : ℕ) := L N / S N * base N η d
def bounds (N U : ℕ) (η : ℝ) (l r : ℕ → ℕ) :=
  ∀ d ∈ D N η U, 1 ≤ l d ∧ l d ≤ r d ∧ r d ≤ N
def controlled (N : ℕ) (η ξ : ℝ) (w : ℕ → ℕ → ℝ) (e : ℕ → ℝ) :=
  (∀ q : ℕ, 0 ≤ e q) ∧
  (∑ q ∈ mods N (σ η), (q.divisors.card:ℝ)^3 * e q) ≤ (N:ℝ)/L N^8 ∧
  ∀ q ∈ mods N (σ η), ∀ l r : ℕ, 1 ≤ l → l ≤ r → r ≤ N →
    |Zap N l r q ξ w - Zsum N l r ξ w / q.totient| ≤ e q ∧
    |Zap N l r q ξ (pos w) - Zsum N l r ξ (pos w) / q.totient| ≤ e q

end QSgn
