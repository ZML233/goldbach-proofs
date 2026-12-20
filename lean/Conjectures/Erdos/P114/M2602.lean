import Conjectures.Erdos.P114.M2599
namespace EHP.Certificates.SexticSmallThird.MiddleFourth
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
def caps : ℕ → ℚ
  | 1 => 520/1000
  | 2 => 800/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | _ => 0
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
abbrev Limit : ℚ := 1999/1000
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
abbrev BoxCovered (box : IntRectangle) := Covered 6 caps Limit box
end EHP.Certificates.SexticSmallThird.MiddleFourth
