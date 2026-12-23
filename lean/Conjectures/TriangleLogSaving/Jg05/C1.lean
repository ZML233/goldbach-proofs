import Conjectures.TriangleLogSaving.Jg05.Data

namespace Conjectures.TriangleLogSaving.Jg05Proof

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_0_1 : rootRangeFast 0 1 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_1_1 : rootRangeFast 1 1 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_2_2 : rootRangeFast 2 2 = true := by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem blk_4_2 : rootRangeFast 4 2 = true := by decide +kernel

end Conjectures.TriangleLogSaving.Jg05Proof
