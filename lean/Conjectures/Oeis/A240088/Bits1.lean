import Conjectures.Oeis.A240088.Bits0

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab320 : ∀ j : Fin 160, checkSlab low high 20000000 320 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab480 : ∀ j : Fin 160, checkSlab low high 20000000 480 j.val = true := by
  decide +kernel

end Polygonal345.Plane
