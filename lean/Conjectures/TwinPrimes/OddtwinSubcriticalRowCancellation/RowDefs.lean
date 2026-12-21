import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.SwitchDefs
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

namespace SubRow
open Hat SubRectSelected
open scoped Classical
noncomputable section

def low : Set ℝ := Set.Ico (6/25) (1/3)
def middle : Set ℝ := Set.Ico (1/3) (19/40)
def upper : Set ℝ := Set.Icc (19/40) (1/2)
def total : Set ℝ := Set.Icc (6/25) (1/2)

def center (t : ℝ) := (if t = 1/2 then (1:ℝ)/2 else 1) * (t - 1/3)
def selWt (I : Set ℝ) (t : ℝ) := if t ∈ I then center t else 0
def marks (I : Set ℝ) := raw I center
def boxRow (i : ℕ) := raw (Hat.box i) (fun _ => 1)
def row {F : Type} [Field F] [Fintype F] (i : ℕ) (I : Set ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  Hat.D κ n s h (boxRow i n) (marks I n)

end
end SubRow
