import Conjectures.Goldbach.ZwsEffective.Page04_00

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs04_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab04_000 : test 17 20 1975001 firstMask04 4300000 5217504 556 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab04_001 : test 17 20 1975001 firstMask04 5217504 6135008 653 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab04_002 : test 17 20 1975001 firstMask04 6135008 7052512 751 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab04_003 : test 17 20 1975001 firstMask04 7052512 7900000 841 = true := by decide +kernel
end ChenQuant
end
