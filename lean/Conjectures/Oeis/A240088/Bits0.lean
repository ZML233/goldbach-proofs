import Conjectures.Oeis.A240088.Planes

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab0 : ∀ j : Fin 160, checkSlab low high 20000000 0 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab160 : ∀ j : Fin 160, checkSlab low high 20000000 160 j.val = true := by
  decide +kernel

end Polygonal345.Plane
