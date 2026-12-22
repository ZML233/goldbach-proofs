import Conjectures.Goldbach.ZwsEffective.Page09_07

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs09_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_000 : test 21 23 44625001 firstMask09 94000000 100291456 7743 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_001 : test 21 23 44625001 firstMask09 100291456 106582912 8228 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_002 : test 21 23 44625001 firstMask09 106582912 112874368 8714 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_003 : test 21 23 44625001 firstMask09 112874368 119165824 9200 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_004 : test 21 23 44625001 firstMask09 119165824 125457280 9686 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_005 : test 21 23 44625001 firstMask09 125457280 131748736 10171 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_006 : test 21 23 44625001 firstMask09 131748736 138040192 10657 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_007 : test 21 23 44625001 firstMask09 138040192 144331648 10361 = true := by decide +kernel
end ChenQuant
end
