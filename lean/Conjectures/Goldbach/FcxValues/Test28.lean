import Conjectures.Goldbach.FcxValues.TableCore

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for all positions of the sum.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace ValueCheck

set_option maxRecDepth 30000 in
theorem Cert28ff : run 2 8 false false (pool 8) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert28ft : run 2 8 false true (pool 8) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert28tf : run 2 8 true false (pool 8) = true := by decide +kernel

end ValueCheck
