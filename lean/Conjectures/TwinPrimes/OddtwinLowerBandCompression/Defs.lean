import Conjectures.TwinPrimes.OddtwinLowerBandCompression.SwitchDefs
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

namespace Compress
open Hat LowerRectSelected EightSecondProof Finset
open scoped Classical
noncomputable section

def low : Set ℝ := Set.Ico (6/25) (1/3)
def middle : Set ℝ := Set.Ico (1/3) (42/100)
def high : Set ℝ := Set.Ico (42/100) (19/40)

def w (c t : ℝ) := (t-c)/(c+1)
def φ (c t : ℝ) := if t ∈ high then w c t else 0
def B (c : ℝ) (I : Set ℝ) := raw I (w c)

lemma w_bound (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |w c t| ≤ 1 := by
  unfold w
  rw [abs_div, abs_of_pos (by positivity : 0 < c+1)]
  exact div_le_one_of_le₀ (abs_le.mpr (by constructor <;> linarith [ht.1, ht.2]))
    (by positivity)

lemma φ_bound (c : ℝ) (hc : 0 < c) (t : ℝ) : |φ c t| ≤ 1 := by
  unfold φ
  split
  next h =>
    apply w_bound c hc
    change t ∈ Set.Ico _ _ at h
    constructor <;> linarith [h.1, h.2]
  · norm_num

end
end Compress
