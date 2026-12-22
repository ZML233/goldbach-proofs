import Conjectures.Goldbach.ZwsEffective.Page03_00

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs03_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab03_000 : test 16 20 1075001 firstMask03 2400000 3383040 394 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab03_001 : test 16 20 1075001 firstMask03 3383040 4300000 500 = true := by decide +kernel
end ChenQuant
end
