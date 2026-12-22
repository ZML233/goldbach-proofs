import Conjectures.Goldbach.ZwsEffective.Page06_00

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs06_01 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab06_012 : test 18 20 6750001 firstMask06 23937184 24723616 2227 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab06_013 : test 18 20 6750001 firstMask06 24723616 25510048 2298 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab06_014 : test 18 20 6750001 firstMask06 25510048 26296480 2368 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab06_015 : test 18 20 6750001 firstMask06 26296480 27000000 2432 = true := by decide +kernel
end ChenQuant
end
