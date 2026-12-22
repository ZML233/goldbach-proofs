import Conjectures.Goldbach.ZwsEffective.Page11_15

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs11_09 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_072 : test 22 23 164875001 firstMask11 641989888 646184192 40406 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_073 : test 22 23 164875001 firstMask11 646184192 650378496 40669 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_074 : test 22 23 164875001 firstMask11 650378496 654572800 40931 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_075 : test 22 23 164875001 firstMask11 654572800 658767104 41193 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab11_076 : test 22 23 164875001 firstMask11 658767104 659500001 41239 = true := by decide +kernel
end ChenQuant
end
