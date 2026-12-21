import Conjectures.Goldbach.FcxValues.TableCore

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for all positions of the sum.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace ValueCheck

set_option maxRecDepth 30000 in
theorem Cert25ff : run 2 5 false false (pool 5) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert25ft : run 2 5 false true (pool 5) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert25tf : run 2 5 true false (pool 5) = true := by decide +kernel

end ValueCheck
