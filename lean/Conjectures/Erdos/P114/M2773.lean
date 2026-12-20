import Conjectures.Erdos.P114.M2767
open Finset
namespace EHP.Certificates
structure PairedHeightTable where
  xCount : ℕ
  yCount : ℕ
  base : ℕ
  row : ℕ → ℕ → Array ℕ
namespace PairedHeightTable
def heights (t : PairedHeightTable) (x y j : ℕ) : ℕ × ℕ :=
  if x < t.xCount ∧ y < t.yCount then
    let entry := ((t.row x (if j = 0 then 0 else 1))[y]?).getD 0
    (entry / t.base, entry % t.base)
  else (0, 0)
theorem valid_of_cells (t : PairedHeightTable) (g : PairedStripGrid)
    (m d : ℕ) (cap : ℕ → ℚ) (v : ℚ)
    (cells : ∀ x : Fin t.xCount, ∀ j : Fin 2, ∀ y : Fin t.yCount,
      g.validPair m d cap v 0 x.val y.val j.val (t.heights x.val y.val j.val)) :
    ∀ x y j : ℕ, g.validPair m d cap v 0 x y j (t.heights x y j) := by
  intro x y j
  by_cases hx : x < t.xCount
  · by_cases hy : y < t.yCount
    · cases j with
      | zero => exact cells ⟨x, hx⟩ 0 ⟨y, hy⟩
      | succ j =>
        have h := cells ⟨x, hx⟩ 1 ⟨y, hy⟩
        change g.validPair m d cap v 0 x y 1 (t.heights x y 1) at h
        simpa only [heights, Nat.succ_ne_zero, one_ne_zero, ite_false,
          PairedStripGrid.validPair, PairedStripGrid.cellTest, stripSignedUpper,
          mul_zero, zero_mul, zero_div, neg_zero] using h
    · simp [heights, hy, PairedStripGrid.validPair]
  · simp [heights, hx, PairedStripGrid.validPair]
end PairedHeightTable
namespace PairedStripGrid
def heightSum (weight : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => heightSum weight j + weight j
theorem heightSum_eq (weight : ℕ → ℕ) (n : ℕ) :
    heightSum weight n = ∑ i ∈ range n, weight i := by
  induction n with
  | zero => simp [heightSum]
  | succ n ih => simp [heightSum, sum_range_succ, ih]
def areaSum (g : PairedStripGrid) (n d : ℕ) (height : ℕ → ℕ → ℕ → ℕ × ℕ)
    (f k : ℕ) : ℕ :=
  heightSum (fun i => let h := g.heightAt n d height f k i; h.1+h.2) (g.count n)
theorem areaSum_eq (g : PairedStripGrid) (n d : ℕ) (height : ℕ → ℕ → ℕ → ℕ × ℕ)
    (f k : ℕ) : g.areaSum n d height f k = g.area n d height f k := by
  exact heightSum_eq _ _
end PairedStripGrid
end EHP.Certificates
