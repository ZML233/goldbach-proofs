import Conjectures.Goldbach.ZwsEffective.Page07_01

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs07_01 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab07_012 : test 19 21 12500001 firstMask07 45874368 47447232 3950 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab07_013 : test 19 21 12500001 firstMask07 47447232 49020096 4081 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab07_014 : test 19 21 12500001 firstMask07 49020096 50000000 4163 = true := by decide +kernel
end ChenQuant
end
