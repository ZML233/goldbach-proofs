import Conjectures.Oeis.A240088.Bits7

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab2560 : ∀ j : Fin 160, checkSlab low high 20000000 2560 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab2720 : ∀ j : Fin 160, checkSlab low high 20000000 2720 j.val = true := by
  decide +kernel

end Polygonal345.Plane
