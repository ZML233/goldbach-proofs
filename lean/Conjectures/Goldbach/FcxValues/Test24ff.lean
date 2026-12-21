import Conjectures.Goldbach.FcxValues.TableCore

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for all positions of the sum.
Adapted from Conjectures.Goldbach.FcxBelow.
-/

namespace ValueCheck

set_option maxRecDepth 30000 in
theorem Cert24ff0 : run 2 4 false false ((pool 4).take 2400) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert24ff1 : run 2 4 false false (((pool 4).drop 2400).take 2400) = true := by decide +kernel

set_option maxRecDepth 30000 in
theorem Cert24ff2 : run 2 4 false false (((pool 4).drop 2400).drop 2400) = true := by decide +kernel

end ValueCheck
