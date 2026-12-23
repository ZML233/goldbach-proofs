import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt10 : Checked rootTest 10 11 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt11 : Checked rootTest 11 12 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt12 : Checked rootTest 12 13 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt13 : Checked rootTest 13 14 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt14 : Checked rootTest 14 15 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt15 : Checked rootTest 15 16 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt16 : Checked rootTest 16 17 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt17 : Checked rootTest 17 18 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt18 : Checked rootTest 18 19 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt19 : Checked rootTest 19 20 := by
  apply checked_range
  decide +kernel

lemma Dense1Pass : Checked rootTest 10 20 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt10 rootTestAt11) (Checked.merge rootTestAt12 (Checked.merge rootTestAt13 rootTestAt14))) (Checked.merge (Checked.merge rootTestAt15 rootTestAt16) (Checked.merge rootTestAt17 (Checked.merge rootTestAt18 rootTestAt19))))

end TLS14
