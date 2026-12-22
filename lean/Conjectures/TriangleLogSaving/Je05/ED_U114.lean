import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_1_28 : chkU 0 2 1 (List.range' 57 58) (List.range' 140 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_1_29 : chkU 0 2 1 (List.range' 57 58) (List.range' 145 5) = true := by
  decide +kernel

end Je05
