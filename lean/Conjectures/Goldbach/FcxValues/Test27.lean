import Conjectures.Goldbach.FcxValues.TableCore

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for all positions of the sum.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace ValueCheck

set_option maxRecDepth 30000 in
theorem Cert27ff : run 2 7 false false (pool 7) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert27ft : run 2 7 false true (pool 7) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert27tf : run 2 7 true false (pool 7) = true := by decide +kernel

end ValueCheck
