import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt20 : Checked rootTest 20 21 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt21 : Checked rootTest 21 22 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt22 : Checked rootTest 22 23 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt23 : Checked rootTest 23 24 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt24 : Checked rootTest 24 25 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt25 : Checked rootTest 25 26 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt26 : Checked rootTest 26 27 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt27 : Checked rootTest 27 28 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt28 : Checked rootTest 28 29 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt29 : Checked rootTest 29 31 := by
  apply checked_range
  decide +kernel

lemma Dense2Pass : Checked rootTest 20 31 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt20 rootTestAt21) (Checked.merge rootTestAt22 (Checked.merge rootTestAt23 rootTestAt24))) (Checked.merge (Checked.merge rootTestAt25 rootTestAt26) (Checked.merge rootTestAt27 (Checked.merge rootTestAt28 rootTestAt29))))

end TLS14
