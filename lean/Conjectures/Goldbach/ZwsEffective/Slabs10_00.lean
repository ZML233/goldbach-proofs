import Conjectures.Goldbach.ZwsEffective.Page10_15

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs10_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_000 : test 22 23 85000001 firstMask10 178500000 182694304 13115 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_001 : test 22 23 85000001 firstMask10 182694304 186888608 13416 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_002 : test 22 23 85000001 firstMask10 186888608 191082912 13717 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_003 : test 22 23 85000001 firstMask10 191082912 195277216 14018 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_004 : test 22 23 85000001 firstMask10 195277216 199471520 14319 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_005 : test 22 23 85000001 firstMask10 199471520 203665824 14620 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_006 : test 22 23 85000001 firstMask10 203665824 207860128 14921 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_007 : test 22 23 85000001 firstMask10 207860128 212054432 15222 = true := by decide +kernel
end ChenQuant
end
