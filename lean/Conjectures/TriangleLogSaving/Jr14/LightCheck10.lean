import Conjectures.TriangleLogSaving.Jr14.Light
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt103 : Checked safeRow 103 107 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt107 : Checked safeRow 107 112 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt112 : Checked safeRow 112 120 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt120 : Checked safeRow 120 140 := by
  apply checked_range
  decide +kernel

lemma LightCheck10Pass : Checked safeRow 103 140 :=
  (Checked.merge (Checked.merge safeRowAt103 safeRowAt107) (Checked.merge safeRowAt112 safeRowAt120))

end TLS14
