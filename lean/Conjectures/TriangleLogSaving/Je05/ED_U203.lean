import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_2_06 : chkU 0 1 2 (List.range' 115 58) (List.range' 30 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_2_07 : chkU 0 1 2 (List.range' 115 58) (List.range' 35 5) = true := by
  decide +kernel

end Je05
