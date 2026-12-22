import Conjectures.Goldbach.ZwsEffective.Page11_15

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs11_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_000 : test 22 23 164875001 firstMask11 340000000 344194304 23033 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_001 : test 22 23 164875001 firstMask11 344194304 348388608 23314 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_002 : test 22 23 164875001 firstMask11 348388608 352582912 23594 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_003 : test 22 23 164875001 firstMask11 352582912 356777216 23875 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_004 : test 22 23 164875001 firstMask11 356777216 360971520 24156 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_005 : test 22 23 164875001 firstMask11 360971520 365165824 24436 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_006 : test 22 23 164875001 firstMask11 365165824 369360128 24717 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_007 : test 22 23 164875001 firstMask11 369360128 373554432 24998 = true := by decide +kernel
end ChenQuant
end
