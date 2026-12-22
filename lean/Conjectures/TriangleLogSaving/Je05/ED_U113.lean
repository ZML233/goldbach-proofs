import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_1_26 : chkU 0 2 1 (List.range' 57 58) (List.range' 130 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_1_27 : chkU 0 2 1 (List.range' 57 58) (List.range' 135 5) = true := by
  decide +kernel

end Je05
