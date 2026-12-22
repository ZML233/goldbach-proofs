import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_2_16 : chkU 0 1 2 (List.range' 115 58) (List.range' 80 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkU_2_17 : chkU 0 1 2 (List.range' 115 58) (List.range' 85 5) = true := by
  decide +kernel

end Je05
