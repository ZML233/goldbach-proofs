import Conjectures.Goldbach.ZwsEffective.Page10_15

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs10_04 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_032 : test 22 23 85000001 firstMask10 312717728 316912032 21207 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_033 : test 22 23 85000001 firstMask10 316912032 321106336 21488 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_034 : test 22 23 85000001 firstMask10 321106336 325300640 21769 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_035 : test 22 23 85000001 firstMask10 325300640 329494944 22049 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_036 : test 22 23 85000001 firstMask10 329494944 333689248 22330 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_037 : test 22 23 85000001 firstMask10 333689248 337883552 22611 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab10_038 : test 22 23 85000001 firstMask10 337883552 340000000 22752 = true := by decide +kernel
end ChenQuant
end
