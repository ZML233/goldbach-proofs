import Conjectures.TriangleLogSaving.Jg05.Data

namespace Conjectures.TriangleLogSaving.Jg05Proof

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb5 : checkBucketRange 21 5 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb6 : checkBucketRange 26 5 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb7 : checkBucketRange 31 4 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb8 : checkBucketRange 35 5 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem cb9 : checkBucketRange 40 4 = true := by decide +kernel

end Conjectures.TriangleLogSaving.Jg05Proof
