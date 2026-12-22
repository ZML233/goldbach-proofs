import Conjectures.Goldbach.ZwsEffective.Page02_00

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs02_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab02_000 : test 15 20 600001 firstMask02 1320000 2335808 299 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab02_001 : test 15 20 600001 firstMask02 2335808 2400000 280 = true := by decide +kernel
end ChenQuant
end
