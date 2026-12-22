import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Defs

noncomputable section
open Finset Filter
open scoped Classical
namespace LWin

open MeasureTheory
open scoped ComplexConjugate

def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t η : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * phase t n * (ArithmeticFunction.vonMangoldt n : ℂ) /
    (Real.sqrt n : ℂ) * (Real.exp (-η * Real.log n) : ℂ)

def coefX {q : ℕ} (χ : DirichletCharacter ℂ q) (t η X : ℝ) (n : ℕ) :=
  coeff χ t η n * ((1 - (n:ℝ)/X : ℝ):ℂ)
