import Conjectures.Erdos.P114.M2834
import Conjectures.Erdos.P114.M2771
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
abbrev integerCell (x y j : ℕ) :=
  let s : Bin := ⟨x,y,(j:ℤ)-36⟩
  grid.septicValid 853 400 755 s (table.height s)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 50000 in
theorem integerCell_sound {x y j : ℕ} (ok : integerCell x y j) : valid x y j :=
  grid.septicValid_sound 853 400 755 _ _ (by decide) (by decide) (by decide) (by decide) ok
end EHP.Certificates.SepticFineStrips.LargeTop
