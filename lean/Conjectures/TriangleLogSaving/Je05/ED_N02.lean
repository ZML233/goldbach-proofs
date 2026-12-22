import Conjectures.TriangleLogSaving.Je05.ED_Chk

namespace Je05

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chkNo_02 : chkNo 1 2 (List.range' 0 57) (List.range' 114 57) = true := by
  decide +kernel

end Je05
