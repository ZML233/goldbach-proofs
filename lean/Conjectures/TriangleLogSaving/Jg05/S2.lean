import Conjectures.TriangleLogSaving.Jg05.Data

namespace Conjectures.TriangleLogSaving.Jg05Proof

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb0 : checkBucketRange 0 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb1 : checkBucketRange 4 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb2 : checkBucketRange 8 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb3 : checkBucketRange 12 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb4 : checkBucketRange 16 5 = true := by decide +kernel

end Conjectures.TriangleLogSaving.Jg05Proof
