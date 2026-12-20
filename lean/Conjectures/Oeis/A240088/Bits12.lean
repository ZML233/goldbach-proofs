import Conjectures.Oeis.A240088.Bits11

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab3840 : ∀ j : Fin 160, checkSlab low high 20000000 3840 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab4000 : ∀ j : Fin 160, checkSlab low high 20000000 4000 j.val = true := by
  decide +kernel

end Polygonal345.Plane
