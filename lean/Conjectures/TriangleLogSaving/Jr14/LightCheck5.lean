import Conjectures.TriangleLogSaving.Jr14.Light
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt33 : Checked safeRow 33 34 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt34 : Checked safeRow 34 35 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt35 : Checked safeRow 35 36 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt36 : Checked safeRow 36 37 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt37 : Checked safeRow 37 38 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma safeRowAt38 : Checked safeRow 38 39 := by
  apply checked_range
  decide +kernel

lemma LightCheck5Pass : Checked safeRow 33 39 :=
  (Checked.merge (Checked.merge safeRowAt33 (Checked.merge safeRowAt34 safeRowAt35)) (Checked.merge safeRowAt36 (Checked.merge safeRowAt37 safeRowAt38)))

end TLS14
