import Conjectures.Oeis.A240088.Bits10

-- SPDX-License-Identifier: Apache-2.0

namespace Polygonal345.Plane

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab3520 : ∀ j : Fin 160, checkSlab low high 20000000 3520 j.val = true := by
  decide +kernel
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem slab3680 : ∀ j : Fin 160, checkSlab low high 20000000 3680 j.val = true := by
  decide +kernel

end Polygonal345.Plane
