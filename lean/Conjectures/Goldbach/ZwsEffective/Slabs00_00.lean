import Conjectures.Goldbach.ZwsEffective.Page00_00

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs00_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab00_000 : test 14 20 187501 firstMask00 605001 750000 106 = true := by decide +kernel
end ChenQuant
end
