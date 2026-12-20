import Conjectures.Oeis.A240088.Bits8

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab2880 : ∀ j : Fin 160, checkSlab low high 20000000 2880 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab3040 : ∀ j : Fin 160, checkSlab low high 20000000 3040 j.val = true := by
  decide +kernel

end Polygonal345.Plane
