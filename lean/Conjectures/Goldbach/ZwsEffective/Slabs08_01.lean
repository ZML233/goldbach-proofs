import Conjectures.Goldbach.ZwsEffective.Page08_03

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs08_01 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_012 : test 20 22 23500001 firstMask08 87748736 90894464 7017 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab08_013 : test 20 22 23500001 firstMask08 90894464 94000000 7257 = true := by decide +kernel
end ChenQuant
end
