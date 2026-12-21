import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.RowDefs

namespace SubCompress
open Hat SubRectSelected
open scoped Classical
noncomputable section

def low : Set ℝ := Set.Ico (6/25) (1/3)
def w (c t : ℝ) := if t < 1/3 then t - min 1 c else 1
def B (c : ℝ) (I : Set ℝ) := raw I (w c)

lemma w_bound (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |w c t| ≤ 1 := by
  unfold w
  split
  · have hl : 0 ≤ min 1 c := le_min zero_le_one hc.le
    have hu : min 1 c ≤ 1 := min_le_left _ _
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · exact abs_one.le

end
end SubCompress
