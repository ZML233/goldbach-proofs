import Conjectures.Erdos.P114.M2837
import Conjectures.Erdos.P114.M2771
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
abbrev integerCell (x y j : ℕ) :=
  let s : Bin := ⟨x,y,(j:ℤ)-24⟩
  grid.sexticValid 709 600 670 0 s (table.height s)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem integerCell_sound {x y j : ℕ} (ok : integerCell x y j) : valid x y j :=
  grid.sexticValid_sound 709 600 670 0 _ _ (by decide) (by decide) (by decide) (by decide) ok
end EHP.Certificates.SexticLinearStrips.SmallFourth
