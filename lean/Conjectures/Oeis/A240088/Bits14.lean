import Conjectures.Oeis.A240088.Bits13

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab4480 : ∀ j : Fin 160, checkSlab low high 20000000 4480 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab4640 : ∀ j : Fin 160, checkSlab low high 20000000 4640 j.val = true := by
  decide +kernel

end Polygonal345.Plane
