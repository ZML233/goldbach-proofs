import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt31 : Checked rootTest 31 33 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt33 : Checked rootTest 33 35 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt35 : Checked rootTest 35 37 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt37 : Checked rootTest 37 39 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt39 : Checked rootTest 39 41 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt41 : Checked rootTest 41 43 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt43 : Checked rootTest 43 45 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt45 : Checked rootTest 45 47 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt47 : Checked rootTest 47 49 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt49 : Checked rootTest 49 51 := by
  apply checked_range
  decide +kernel

lemma Dense3Pass : Checked rootTest 31 51 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt31 rootTestAt33) (Checked.merge rootTestAt35 (Checked.merge rootTestAt37 rootTestAt39))) (Checked.merge (Checked.merge rootTestAt41 rootTestAt43) (Checked.merge rootTestAt45 (Checked.merge rootTestAt47 rootTestAt49))))

end TLS14
