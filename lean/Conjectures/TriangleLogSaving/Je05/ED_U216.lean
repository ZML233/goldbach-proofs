import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_2_32 : chkU 0 1 2 (List.range' 115 58) (List.range' 160 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_2_33 : chkU 0 1 2 (List.range' 115 58) (List.range' 165 6) = true := by
  decide +kernel

end Je05
