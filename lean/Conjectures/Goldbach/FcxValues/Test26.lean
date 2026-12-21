import Conjectures.Goldbach.FcxValues.TableCore

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for all positions of the sum.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace ValueCheck

set_option maxRecDepth 30000 in
theorem Cert26ff : run 2 6 false false (pool 6) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert26ft : run 2 6 false true (pool 6) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert26tf : run 2 6 true false (pool 6) = true := by decide +kernel

end ValueCheck
