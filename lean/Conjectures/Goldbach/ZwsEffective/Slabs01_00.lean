import Conjectures.Goldbach.ZwsEffective.Page01_00

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- Research.ZwsFinite.Quant.Slabs01_00 -/
section
namespace ChenQuant
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
theorem slab01_000 : test 15 20 330001 firstMask01 750000 1320000 186 = true := by decide +kernel
end ChenQuant
end
