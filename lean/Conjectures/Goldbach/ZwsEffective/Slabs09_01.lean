import Conjectures.Goldbach.ZwsEffective.Page09_07

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs09_01 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_008 : test 21 23 44625001 firstMask09 144331648 150623104 10813 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_009 : test 21 23 44625001 firstMask09 150623104 156914560 11264 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_010 : test 21 23 44625001 firstMask09 156914560 163206016 11716 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_011 : test 21 23 44625001 firstMask09 163206016 169497472 12167 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_012 : test 21 23 44625001 firstMask09 169497472 175788928 12619 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab09_013 : test 21 23 44625001 firstMask09 175788928 178500000 12814 = true := by decide +kernel
end ChenQuant
end
