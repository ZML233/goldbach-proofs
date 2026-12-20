import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Bands
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Interface

open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def firstBase (X : ℕ) := (X:ℝ) ^ (7/20:ℝ)
def lastBase (X : ℕ) := (X:ℝ) ^ (13/20:ℝ)

def firstSet (W X : ℕ) (r : Bool) :=
  band W r (firstBase X) (1.1 * firstBase X)
def lastSet (W X : ℕ) (s : Bool) :=
  band W s (lastBase X) (1.1 * lastBase X)
def pairs (W X : ℕ) (r s : Bool) := firstSet W X r ×ˢ lastSet W X s

def signed (r s : Bool) : ℤ := if r = s then -2 else 2

def weighted (W X : ℕ) (r s : Bool) (a : ℕ) :=
  ∑ z ∈ pairs W X r s,
    if (nq (signed r s) a (z.1*z.2)).Prime then Real.log (nq (signed r s) a (z.1*z.2)) else 0

def hits (W X : ℕ) (r s : Bool) (a : ℕ) :=
  (pairs W X r s).filter fun z =>
    Nat.Prime (if r = s then a*z.1*z.2-2 else a*z.1*z.2+2)

def stat (W X : ℕ) (r s : Bool) (a : ℕ) : ℝ :=
  Real.log X * W.totient / W * (hits W X r s a).card / (pairs W X r s).card

def diff (W X : ℕ) (r : Bool) (a : ℕ) :=
  stat W X r r a - stat W X r (!r) a

def rawDiff (W X : ℕ) (r : Bool) (a : ℕ) :=
  weighted W X r r a - weighted W X r (!r) a

def Normalize75 : Prop := ∀ W X a : ℕ, ∀ r : Bool,
  2 ≤ W → 100 ≤ X → 1 ≤ a →
  0 < ((firstSet W X r).card:ℝ) →
  0 < ((lastSet W X r).card:ℝ) →
  |((lastSet W X (!r)).card:ℝ) - (lastSet W X r).card| * Real.log X ≤
    ((lastSet W X r).card:ℝ)/50 →
  |diff W X r a| ≤ Real.log X ∧
    |diff W X r a| ≤ 0.75 + |rawDiff W X r a| / (pairs W X r r).card

end OppositeT75
