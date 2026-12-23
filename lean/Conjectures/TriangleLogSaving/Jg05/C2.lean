import Conjectures.TriangleLogSaving.Jg05.Data

namespace Conjectures.TriangleLogSaving.Jg05Proof

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_6_2 : rootRangeFast 6 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_8_3 : rootRangeFast 8 3 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_11_6 : rootRangeFast 11 6 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_17_50 : rootRangeFast 17 50 = true := by decide +kernel

end Conjectures.TriangleLogSaving.Jg05Proof
