import Conjectures.Goldbach.FcxFull.TableCore

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for all positions of the sum.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace FullCheck

set_option maxRecDepth 30000 in
theorem Cert23ff : run 2 3 false false (pool 7) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert23ft : run 2 3 false true (pool 7) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert23tf : run 2 3 true false (pool 7) = true := by decide +kernel

end FullCheck
