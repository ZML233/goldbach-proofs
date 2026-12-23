import Conjectures.Bsd.ClosureExportRadcomC03ext4
import Conjectures.Bsd.ClosureExportRadcomC03ext3
import Conjectures.Bsd.ClosureExportRadcomC03ext2
import Conjectures.Bsd.ClosureExportRadcomC03ext
import Conjectures.Bsd.ClosureExportRadcomC03ext5a
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1
import Conjectures.Bsd.ClosureExportRadcomC03ext5b2
import Conjectures.Bsd.ClosureExportRadcomC03ext5c
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ARSum
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ShaFlags

/-
BSD desk C03 extension 5e export: ShaFiniteness/Flags/SimpleDensity + its 15
ShaFiniteness dependencies, plus the two AR sum helpers GapSum/WindowSum they need
(Sub.lean imports Rank/GapSum).  Exports SimpleOn / Lives / dense_simpleOn /
dense_simple and the Levels/Spread/Push/Coalesce/Convex/Levels* API.
Built over accepted 5d/5c/5b2/5b1/5a + C03ext4/3/2/ext + C03V2.
Carrier: C03/Carpet/Win/Potential.lean tangent_zero.
-/

noncomputable section

namespace Conjectures.Bsd

theorem ClosureExportRadcomC03ext5e {a c : ℝ} (h : ∀ u : ℝ, 0 < u → u * a ≤ c * u ^ 2) :
    a ≤ 0 := by
  by_contra! ha
  obtain ⟨u, hu, hlt⟩ := exists_pos_mul_lt ha c
  linarith only [mul_lt_mul_of_pos_left hlt hu, h u hu]

end Conjectures.Bsd
