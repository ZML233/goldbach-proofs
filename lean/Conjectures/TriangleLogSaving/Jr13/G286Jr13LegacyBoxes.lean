import Conjectures.TriangleLogSaving.Jr13.G286Jr13LegacyBoxesCore
import Conjectures.TriangleLogSaving.Je09.Boxes

namespace JR13

theorem trustedLegacyBoxes : LegacyBoxSound := by
  intro p q hp hq A ha hc e light
  exact TLS09.clash (p := p) (q := q) hp hq (A := A) ha hc e light

end JR13
