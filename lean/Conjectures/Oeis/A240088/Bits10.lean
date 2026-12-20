import Conjectures.Oeis.A240088.Bits9

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab3200 : ∀ j : Fin 160, checkSlab low high 20000000 3200 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab3360 : ∀ j : Fin 160, checkSlab low high 20000000 3360 j.val = true := by
  decide +kernel

end Polygonal345.Plane
