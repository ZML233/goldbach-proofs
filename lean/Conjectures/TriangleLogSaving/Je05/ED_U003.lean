import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_0_06 : chkU 1 2 0 (List.range' 0 57) (List.range' 30 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_0_07 : chkU 1 2 0 (List.range' 0 57) (List.range' 35 5) = true := by
  decide +kernel

end Je05
