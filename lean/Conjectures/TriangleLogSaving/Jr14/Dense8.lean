import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt928 : Checked rootTest 928 950 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt950 : Checked rootTest 950 977 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt977 : Checked rootTest 977 1019 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt1019 : Checked rootTest 1019 1133 := by
  apply checked_range
  decide +kernel

lemma Dense8Pass : Checked rootTest 928 1133 :=
  (Checked.merge (Checked.merge rootTestAt928 rootTestAt950) (Checked.merge rootTestAt977 rootTestAt1019))

end TLS14
