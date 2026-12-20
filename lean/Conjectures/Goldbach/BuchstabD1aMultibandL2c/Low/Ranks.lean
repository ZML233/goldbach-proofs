import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold and
BuchstabD1aMultibandL1 at aad9fe7. Changed sieve threshold, bands, grid and reward.
-/
section
namespace L2c07.Pack.Dense
set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert2 : cost 2 = 14121783569 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert3 : cost 3 = 2 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert4 : cost 4 = 192247700 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert5 : cost 5 = 331423265 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert6 : cost 6 = 68502496 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert7 : cost 7 = 498120 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert8 : cost 8 = 14 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert9 : cost 9 = 0 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem cert10 : cost 10 = 0 := by decide +kernel
end L2c07.Pack.Dense

end
