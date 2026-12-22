import Conjectures.Goldbach.ZwsEffective.Page08_03

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs08_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_000 : test 20 22 23500001 firstMask08 50000000 53145728 4425 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_001 : test 20 22 23500001 firstMask08 53145728 56291456 4687 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_002 : test 20 22 23500001 firstMask08 56291456 59437184 4949 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_003 : test 20 22 23500001 firstMask08 59437184 62582912 5211 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_004 : test 20 22 23500001 firstMask08 62582912 65728640 5472 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_005 : test 20 22 23500001 firstMask08 65728640 68874368 5734 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_006 : test 20 22 23500001 firstMask08 68874368 72020096 5560 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_007 : test 20 22 23500001 firstMask08 72020096 75165824 5803 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_008 : test 20 22 23500001 firstMask08 75165824 78311552 6046 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_009 : test 20 22 23500001 firstMask08 78311552 81457280 6289 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_010 : test 20 22 23500001 firstMask08 81457280 84603008 6532 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_011 : test 20 22 23500001 firstMask08 84603008 87748736 6774 = true := by decide +kernel
end ChenQuant
end
