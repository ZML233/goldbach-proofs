import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Interval

open Filter Finset Topology ProductiveT70

noncomputable section
namespace OppositeT75

def band (W : ℕ) (r : Bool) (x y : ℝ) :=
  (ps x y).filter fun p => p % W = if r then 1 else W-1

def Ap75 : Prop := ∀ W : ℕ, 2 ≤ W → ∀ r : Bool, ∀ w : ℝ, 1 < w → w ≤ 2 →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c * x ≤ ((band W r x (w*x)).card:ℝ) * Real.log x ∧
      |((band W (!r) x (w*x)).card:ℝ) - (band W r x (w*x)).card| * Real.log x ≤
        ((band W r x (w*x)).card:ℝ) / 100

end OppositeT75
