import Conjectures.TriangleLogSaving.Jr14.Triangles
import Conjectures.TriangleLogSaving.Jr14.Covers

/- SPDX-License-Identifier: Apache-2.0
Data regenerated for the nine-point gadget tile; layout and checking
scheme adapted from the community proof Conjectures.TriangleLogSaving.Je09, goldbach-proofs. -/

namespace TLS14
open Finset

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt86 : Checked rootTest 86 92 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt92 : Checked rootTest 92 99 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt99 : Checked rootTest 99 123 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt123 : Checked rootTest 123 320 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt320 : Checked rootTest 320 467 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt467 : Checked rootTest 467 530 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt530 : Checked rootTest 530 604 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt604 : Checked rootTest 604 655 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt655 : Checked rootTest 655 700 := by
  apply checked_range
  decide +kernel

set_option maxHeartbeats 190000000 in
set_option maxRecDepth 16384 in
lemma rootTestAt700 : Checked rootTest 700 706 := by
  apply checked_range
  decide +kernel

lemma Dense5Pass : Checked rootTest 86 706 :=
  (Checked.merge (Checked.merge (Checked.merge rootTestAt86 rootTestAt92) (Checked.merge rootTestAt99 (Checked.merge rootTestAt123 rootTestAt320))) (Checked.merge (Checked.merge rootTestAt467 rootTestAt530) (Checked.merge rootTestAt604 (Checked.merge rootTestAt655 rootTestAt700))))

end TLS14
