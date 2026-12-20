import Conjectures.BrownianBuriedPoints.Clock.Price

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

def dy (j : ℕ) : ℝ := (1/2:ℝ)^j
def count (j : ℕ) : ℕ := 2^(j*8)
abbrev Cell (j : ℕ) := Fin (count j)
def left {j : ℕ} (i : Cell j) : ℝ := i.val * (dy j)^8
def right {j : ℕ} (i : Cell j) : ℝ := (i.val+1:ℝ) * (dy j)^8

lemma dy_pos (j : ℕ) : 0 < dy j := by unfold dy; positivity

lemma dy_le (j : ℕ) : dy j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma dy_tends : Tendsto dy atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma grid_size (j : ℕ) : (count j : ℝ) * (dy j)^8 = 1 := by
  unfold count dy
  push_cast
  rw [← pow_mul,← mul_pow]
  norm_num

variable {j : ℕ} {t : ℝ}

lemma left_nonneg (i : Cell j) : 0 ≤ left i := by unfold left dy; positivity

lemma cell_len (i : Cell j) : right i - left i = (dy j)^8 := by unfold right left; ring

lemma cell_lt (i : Cell j) : left i < right i := by
  rw [← sub_pos,cell_len]; exact pow_pos (dy_pos _) _

lemma right_le (i : Cell j) : right i ≤ 1 := by
  rw [← grid_size j]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (by positivity)

lemma reverse_cell (i : Cell j) :
    left i.rev = 1-right i ∧ right i.rev = 1-left i := by
  have he : (i.rev.val:ℝ) + (i.val:ℝ) + 1 = (count j:ℝ) := by
    exact_mod_cast (show i.rev.val + i.val + 1 = count j by simp [Fin.rev]; omega)
  have hs := grid_size j
  rw [← he] at hs
  unfold left right
  constructor <;> linarith

lemma cover_cell (ht : t ∈ I_unit) (j : ℕ) :
    ∃ i : Cell j, t ∈ Icc (left i) (right i) := by
  let d := (dy j)^8
  have hd : 0 < d := pow_pos (dy_pos _) _
  have hn : 0 < count j := by unfold count; positivity
  rcases ht.2.eq_or_lt with he|hl
  · let i : Cell j := ⟨count j-1,by omega⟩
    have heq : right i = 1 := by
      rw [right,show (i.val:ℝ)+1 = (count j:ℝ) by
        exact_mod_cast (show i.val+1 = count j by unfold i; simp; omega)]
      exact grid_size _
    exact ⟨i,⟨(cell_lt i).le.trans_eq (heq.trans he.symm),he.le.trans_eq heq.symm⟩⟩
  have h₁ := Nat.floor_le (div_nonneg ht.1 hd.le)
  have h₂ := Nat.lt_floor_add_one (t/d)
  have hi : ⌊t/d⌋₊ < count j := by
    have h' : ((⌊t/d⌋₊:ℕ):ℝ) < count j := h₁.trans_lt
      ((div_lt_iff₀ hd).mpr (by rw [show (count j:ℝ)*d = 1 from grid_size _]; exact hl))
    exact_mod_cast h'
  exact ⟨⟨_,hi⟩,⟨(le_div_iff₀ hd).mp h₁,((div_lt_iff₀ hd).mp h₂).le⟩⟩

end
end Conjectures.BrownianBuriedPoints.ClockAux
