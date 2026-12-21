import Conjectures.Goldbach.ZwsAll.GlobalOrderedTicksDataPart01
import Conjectures.Goldbach.ZwsAll.GlobalOrderedTicksDataPart02
import Conjectures.Goldbach.ZwsAll.GlobalOrderedTicksDataPart03
import Conjectures.Goldbach.ZwsAll.GlobalOrderedTicksDataPart04
import Conjectures.Goldbach.ZwsAll.GlobalOrderedTicksDataPart05

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Reflection.GlobalOrderedTicksData -/
section
namespace SpectralChen.Intervals.Rows.Ordered.Ticks

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem certificate (j : Nat) (hl : 154 ≤ j) (hh : j ≤ 416) : Valid j := by
  rcases (Nat.lt_or_ge 362 j).symm with h1 | h1
  · exact ticksDataBlock01 j hl h1
  rcases (Nat.lt_or_ge 386 j).symm with h2 | h2
  · exact ticksDataBlock02 j h1 h2
  rcases (Nat.lt_or_ge 400 j).symm with h3 | h3
  · exact ticksDataBlock03 j h2 h3
  rcases (Nat.lt_or_ge 409 j).symm with h4 | h4
  · exact ticksDataBlock04 j h3 h4
  exact ticksDataBlock05 j h4 hh

end SpectralChen.Intervals.Rows.Ordered.Ticks
end
