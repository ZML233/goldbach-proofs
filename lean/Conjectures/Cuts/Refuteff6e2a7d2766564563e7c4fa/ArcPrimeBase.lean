import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcBase
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! The character estimate and its target for bounded periodic coefficients.
The sole analytic premise is the statement of the character estimate. -/

namespace GN06.Arc

open Finset
open scoped Classical
noncomputable section

def expSum (f : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, f m * phase (m * α)

def vM (m : ℕ) : ℂ := ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)

/-- The type of Goldbach.majorArc_character_bound after its GRH argument. -/
def Character : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ),
    2 ≤ N → |β| ≤ 1 / 2 →
    ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
      (if χ = 1 then expSum (fun _ => 1) N β else 0)‖ ≤
      K * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) * Real.log (2 * q * N) ^ 2

/-- A uniform estimate with main term given by the mean over the units. -/
def PeriodicPrime : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (lo hi X : ℕ) (β : ℝ) (A : ℕ → ℂ),
    3 ≤ lo → lo ≤ hi → hi ≤ 2 * X → q < lo → |β| ≤ 1 / 2 →
    Function.Periodic A q → (∀ n, ‖A n‖ ≤ 1) →
    ‖(∑ n ∈ Icc lo hi, (logPrime n : ℂ) * A n * phase (n * β)) -
       unitMean q A * (∑ n ∈ Icc lo hi, phase (n * β))‖ ≤
      C * Real.sqrt q * Real.sqrt X * Real.sqrt (1 + 2 * (X : ℝ) * |β|) *
        Real.log (4 * (q : ℝ) * X)^2

end
end GN06.Arc
