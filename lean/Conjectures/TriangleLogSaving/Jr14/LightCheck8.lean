import Conjectures.TriangleLogSaving.Jr14.Light
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt65 : Checked safeRow 65 66 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt66 : Checked safeRow 66 69 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt69 : Checked safeRow 69 72 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt72 : Checked safeRow 72 75 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt75 : Checked safeRow 75 78 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt78 : Checked safeRow 78 80 := by
  apply checked_range
  decide +kernel

lemma LightCheck8Pass : Checked safeRow 65 80 :=
  (Checked.merge (Checked.merge safeRowAt65 (Checked.merge safeRowAt66 safeRowAt69)) (Checked.merge safeRowAt72 (Checked.merge safeRowAt75 safeRowAt78)))

end TLS14
