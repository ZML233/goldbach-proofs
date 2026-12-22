import Conjectures.Goldbach.ZwsEffective.Page05_00

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs05_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_000 : test 17 20 3625001 firstMask05 7900000 8817504 939 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_001 : test 17 20 3625001 firstMask05 8817504 9735008 952 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_002 : test 17 20 3625001 firstMask05 9735008 10652512 1041 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_003 : test 17 20 3625001 firstMask05 10652512 11570016 1131 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_004 : test 17 20 3625001 firstMask05 11570016 12487520 1221 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_005 : test 17 20 3625001 firstMask05 12487520 13405024 1310 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_006 : test 17 20 3625001 firstMask05 13405024 14322528 1400 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab05_007 : test 17 20 3625001 firstMask05 14322528 14500000 1417 = true := by decide +kernel
end ChenQuant
end
