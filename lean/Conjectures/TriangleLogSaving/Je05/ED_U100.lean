import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_1_00 : chkU 0 2 1 (List.range' 57 58) (List.range' 0 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_1_01 : chkU 0 2 1 (List.range' 57 58) (List.range' 5 5) = true := by
  decide +kernel

end Je05
